"""All wire sessions of the paper: python prototype/wire_all.py"""
import time
import run_wire as w

if __name__ == "__main__":
    w.main_run("x1", 8, 10)      # a confederate, contained by migration
    w.main_run("x0", 4, 10)      # the flagged account
    w.main_run("h1", 4, 10)      # an honest player
    for cond, tag in (("null", "null"), ("tantalus", "tantalus"), ("null", "nullb")):
        # client within range of the chests: the engine's own broadcast
        t0 = time.time()
        res = w.session(cond, "x1", 1, 20, f"x1_near_{tag}", near=True)
        print(f"x1_near_{tag}", res.get("summary"), res.get("errors") or "", f"{time.time() - t0:.0f}s", flush=True)
