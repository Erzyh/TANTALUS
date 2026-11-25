"""Deterministic cooperative scheduler.

A service operation is a generator; each ``yield`` marks an I/O boundary
(a DB round trip, an RPC, a lock wait) where another request may run.  The
scheduler interleaves tasks either from an explicit *script* (to reproduce a
known race exactly) or from a seeded RNG (to search interleavings), and can
kill a task at a yield to model a crash or disconnect: writes the task
already committed stay, the rest never happen.
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import Any, Generator, Iterable

Op = Generator[str, None, Any]


@dataclass
class Task:
    name: str
    gen: Op
    started: bool = False
    done: bool = False
    crashed: bool = False
    result: Any = None
    error: BaseException | None = None


@dataclass
class RunResult:
    results: dict[str, Any] = field(default_factory=dict)
    errors: dict[str, BaseException] = field(default_factory=dict)
    crashed: list[str] = field(default_factory=list)
    trace: list[tuple[str, str]] = field(default_factory=list)


class Scheduler:
    """Run tasks to completion.

    script: entries ``"name"`` (step that task to its next yield) or
        ``"!name"`` (crash it); entries for finished tasks are skipped.
    seed: after the script, pick the next task uniformly at random with this
        seed; without a seed, run remaining tasks in spawn order.
    crash_prob / crashable: with a seed, crash a started task in
        ``crashable`` with this probability whenever it is picked.
    """

    def __init__(
        self,
        *,
        script: Iterable[str] = (),
        seed: int | None = None,
        crash_prob: float = 0.0,
        crashable: Iterable[str] = (),
        max_steps: int = 100_000,
    ):
        self.script = list(script)
        self.rng = random.Random(seed) if seed is not None else None
        self.crash_prob = crash_prob
        self.crashable = frozenset(crashable)
        self.max_steps = max_steps
        self.tasks: dict[str, Task] = {}
        self._result = RunResult()

    def spawn(self, name: str, gen: Op) -> None:
        if name in self.tasks:
            raise ValueError(f"duplicate task {name}")
        self.tasks[name] = Task(name, gen)

    def _step(self, t: Task) -> None:
        t.started = True
        try:
            label = next(t.gen)
            self._result.trace.append((t.name, str(label)))
        except StopIteration as stop:
            t.done, t.result = True, stop.value
            self._result.trace.append((t.name, "<done>"))
        except Exception as exc:  # a failing request, not a scheduler bug
            t.done, t.error = True, exc
            self._result.trace.append((t.name, f"<error {type(exc).__name__}: {exc}>"))

    def _crash(self, t: Task) -> None:
        t.gen.close()
        t.done = t.crashed = True
        self._result.trace.append((t.name, "<crash>"))

    def run(self) -> RunResult:
        for entry in self.script:
            crash = entry.startswith("!")
            t = self.tasks[entry.lstrip("!")]
            if t.done:
                continue
            self._crash(t) if crash else self._step(t)

        steps = 0
        while runnable := [t for t in self.tasks.values() if not t.done]:
            steps += 1
            if steps > self.max_steps:
                raise RuntimeError("scheduler step budget exhausted")
            if self.rng is None:
                self._step(runnable[0])
                continue
            t = self.rng.choice(runnable)
            if (
                self.crash_prob
                and t.started
                and t.name in self.crashable
                and self.rng.random() < self.crash_prob
            ):
                self._crash(t)
            else:
                self._step(t)

        r = self._result
        for t in self.tasks.values():
            if t.crashed:
                r.crashed.append(t.name)
            elif t.error is not None:
                r.errors[t.name] = t.error
            else:
                r.results[t.name] = t.result
        return r


def drive(gen: Op) -> Any:
    """Run one operation to completion with no interleaving."""
    try:
        while True:
            next(gen)
    except StopIteration as stop:
        return stop.value
