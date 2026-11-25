#!/bin/sh
# Fetch the public datasets used by the real-data evaluation. They are not
# redistributed with the artifact.
#   TGB tgbl-coin-v2   CC BY-NC (Huang et al., Temporal Graph Benchmark)
#   Hop airdrop data   no LICENSE file; research use, fetched from the
#                      published repository (branch master, last push 2023-09-14)
set -e
cd "$(dirname "$0")/data"
mkdir -p hop/transfers tgb
HOP=https://raw.githubusercontent.com/hop-protocol/hop-airdrop/master/src/data
API=repos/hop-protocol/hop-airdrop/contents/src/data/transfers

list() {  # names of the files in one transfers/ folder (gh avoids the anonymous rate limit)
  if command -v gh >/dev/null 2>&1; then
    gh api "$API/$1" --jq '.[].name'
  else
    curl -s "https://api.github.com/$API/$1" | python -c "import sys,json; [print(x['name']) for x in json.load(sys.stdin)]"
  fi | tr -d '\r'
}

curl -sSfL -o hop/groups.json "$HOP/groups.json"
curl -sSfL -o hop/eliminatedSybilAttackers.csv "$HOP/eliminatedSybilAttackers.csv"
for d in nativeTokenTransfers erc20TokenTransfers hopTransfers; do
  mkdir -p "hop/transfers/$d"
  list "$d" > "hop/transfers/$d.list"
  while read -r f; do
    [ -s "hop/transfers/$d/$f" ] || curl -sSfL -o "hop/transfers/$d/$f" "$HOP/transfers/$d/$f"
  done < "hop/transfers/$d.list"
done
[ -s tgb/tgbl-coin-v2.zip ] || curl -sSfL -o tgb/tgbl-coin-v2.zip \
  https://object-arbutus.alliancecan.ca/swift/v1/14c95234f6cd4a21a47deafe20cce2a7/tgb/tgbl-coin-v2.zip
sha256sum tgb/tgbl-coin-v2.zip hop/groups.json > checksums.txt
echo done
