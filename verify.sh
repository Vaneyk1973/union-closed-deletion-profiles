#!/usr/bin/env bash
# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
# Run from a working copy with mathlib dependencies installed.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/build/lib/lean replay
while read -r module; do
  lake env lean -j2 -o ".lake/build/lib/lean/$module.olean" "$module.lean" > "replay/$module.log" 2>&1 || { tail -60 "replay/$module.log"; exit 1; }
  printf 'Compiled %s\n' "$module"
done < modules.txt
mapfile -t roots < <(python3 -c 'import json;print(*json.load(open("config.json"))["theorem_names"],sep="\n")')
test "${#roots[@]}" -ge 1
extra=(Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for mod in Challenge Solution; do
  lake env leanexport "$mod" -- "${roots[@]}" "${extra[@]}" > "replay/$mod.ndjson"
done
sha256sum replay/*.ndjson > replay/exports.sha256
lake check --paranoid --from-export replay/Solution.ndjson --json > replay/check.json &
proof_pid=$!
lake comparator --paranoid --config config.json --challenge-from-export replay/Challenge.ndjson --solution-from-export replay/Solution.ndjson --json > replay/comparison.json &
compare_pid=$!
failed=0
wait "$proof_pid" || failed=1
wait "$compare_pid" || failed=1
if [ "$failed" != 0 ]; then exit 1; fi
python3 - <<'PY'
import json
for kind in ['check','comparison']:
    obj=json.load(open('replay/'+kind+'.json'))
    r=obj['report']
    if not (obj['judgement']=='accepted' and obj['sandboxed'] and len(r['kernel_reports'])==6
            and all(k['judgement']=='success' for k in r['kernel_reports'].values())
            and r['check_axioms']['judgement']=='success'
            and (kind!='comparison' or r['compare_statements']['judgement']=='success')):
        raise SystemExit(kind+' failed')
    print(kind,'6/6')
PY
