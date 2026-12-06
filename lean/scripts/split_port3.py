import sys
sys.stdout.reconfigure(encoding="utf-8")
src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
lines = open(src, encoding="utf-8").read().split("\n")

# the SHUNK port: only what is NOT in the closure:
#   A' = the lengths + headSigOk6_true + the two extracts (lines 10-80)
#   E' = the sig theorem (227-250) + the bridges (251-302) + the eval (303-315)
# B'/C'/D' are DUPLICATES (the closure has the groups/coverage/grpScan/F6s2idx).

import os
for old in ["B5QS2PortA.lean", "B5QS2PortB.lean", "B5QS2PortC.lean", "B5QS2PortD.lean", "B5QS2PortE.lean"]:
    fp = os.path.join(outdir, old)
    if os.path.exists(fp):
        os.remove(fp)

blockA = lines[9:80]
# strip the orphaned def-docstrings (the defs are the closure's)
tA = "\n".join(blockA)
for orphan in ["/-- The paired views (the gates with their sigs; the rest reps with theirs). -/\n",
               "/-- The head signatures ARE the actual evals on the six signature points. -/\n",
               "/-- The rest signatures ARE the actual evals on the six signature points. -/\n"]:
    tA = tA.replace(orphan, "", 1)
tA = tA.replace("    (zipW censusClass6 headSig6) headSigOk6_true\n    (censusClass6.getD i G0, headSig6.getD i [])\n    (zipW_mem G0 [] censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)",
                "    (zipW censusClass6 headSig6) headSigOk6_true\n    (censusClass6.getD i G0, headSig6.getD i [])\n    (zipW_mem censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)")
tA = tA.replace("    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true\n    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])\n    (zipW_mem (0, 0) [] restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)",
                "    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true\n    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])\n    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)")
tA = tA.replace("simp only [bool_and_eq_true] at h", "simp only [Bool.and_eq_true] at h")
# strip the duplicate defs (the closure supplies them): each def + its
# continuation lines; the blank or the next decl ends the def's block
outA = []
skip = False
for l in tA.split("\n"):
    s = l.strip()
    if s.startswith("def headData6") or s.startswith("def restData6s2") or \
       s.startswith("def headSigOk6 ") or s.startswith("def restSigOk6s2 "):
        skip = True
        continue
    if skip:
        if s == "" or s.startswith("theorem") or s.startswith("--"):
            skip = False
        else:
            continue
    outA.append(l)
tA = "\n".join(outA)

blockA = tA.split("\n")

blockE = lines[226:315]

A_IMP = """import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QFixRestSig

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

"""
def wr(name, body, imports):
    fp = os.path.join(outdir, name)
    if os.path.exists(fp):
        os.remove(fp)
    with open(fp, "w", encoding="utf-8", newline="\n") as f:
        f.write(imports + "\n".join(body) + "\n" + "end B5Q" + "\n")
    print(name, "written,", len(body), "lines")

wr("B5QS2PortA.lean", blockA, A_IMP)
E_IMP = A_IMP + "\nimport LeanReceipts.B5QS2PortA\n\n"
wr("B5QS2PortE.lean", blockE, E_IMP)
