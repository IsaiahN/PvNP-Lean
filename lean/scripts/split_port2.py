import sys
sys.stdout.reconfigure(encoding="utf-8")
src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
lines = open(src, encoding="utf-8").read().split("\n")

# the CORRECT ranges (verified against the source):
#   the defs + the lengths + the extracts: lines 10-80 (the rest extract ends at 80)
#   the groups + the coverage + the grpScan + the F6s2idx + the sig + the bridges/eval: 96-315
block = lines[9:80] + [""] + lines[95:315]

hdr = """import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

"""
slines = (hdr + "\n".join(block) + "\n\nend B5Q\n").split("\n")

# boundaries by content
def idx(pred, start=0):
    for i in range(start, len(slines)):
        if pred(slines[i]):
            return i
    return -1

i_cov = idx(lambda l: l.strip().startswith("theorem headCov6_true"))
i_grp = idx(lambda l: l.strip().startswith("def grpScan6s2"))
i_fidx = idx(lambda l: l.strip().startswith("theorem F6s2_len"))
i_sig = idx(lambda l: l.strip().startswith("theorem prodDodgeFree6s2_sig"))
i_end = idx(lambda l: l.strip() == "end B5Q")
print("boundaries:", i_cov, i_grp, i_fidx, i_sig, i_end)

hdrpart = slines[:i_cov]
blockA = slines[11:i_cov]          # the lengths + the extracts (the duplicate defs stripped below)
blockB = slines[i_cov:i_grp]     # the coverage theorems
blockC = slines[i_grp:i_fidx]    # the group scan
blockD = slines[i_fidx:i_sig]    # the F6s2idx defs + the checks
blockE = slines[i_sig:i_end]     # the sig theorem + the bridges + the eval

# strip the duplicate defs from A (the closure supplies them)
out = []
skip = False
for l in blockA:
    s = l.strip()
    if s.startswith("def headData6") or s.startswith("def restData6s2") or \
       s.startswith("def headSigOk6 ") or s.startswith("def restSigOk6s2 "):
        skip = True
        continue
    if skip:
        if s == "":
            skip = False
        continue
    out.append(l)
blockA = out

# the extracts: the unfolded hz + the implicit zipW_mem (the correct census6_len=164 chain)
tA = "\n".join(blockA)
tA = tA.replace("""    (zipW censusClass6 headSig6) headSigOk6_true
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem G0 [] censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)""",
"""    (zipW censusClass6 headSig6) headSigOk6_true
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)""")
tA = tA.replace("""    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem (0, 0) [] restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)""",
"""    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)""")
tA = tA.replace("simp only [bool_and_eq_true] at h", "simp only [Bool.and_eq_true] at h")
blockA = tA.split("\n")

A_IMP = """import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

"""
def wr(name, body, imports):
    with open(name, "w", encoding="utf-8", newline="\n") as f:
        f.write(imports + "\n".join(body) + "\n" + "end B5Q" + "\n")
    print(name, "written,", len(body), "lines")

import os
for old in ["B5QS2PortA.lean", "B5QS2PortB.lean", "B5QS2PortC.lean", "B5QS2PortD.lean", "B5QS2PortE.lean"]:
    fp = os.path.join(outdir, old)
    if os.path.exists(fp):
        os.remove(fp)

wr(os.path.join(outdir, "B5QS2PortA.lean"), blockA, A_IMP)
wr(os.path.join(outdir, "B5QS2PortB.lean"), blockB, A_IMP + "\nimport LeanReceipts.B5QS2PortA\n\n")
wr(os.path.join(outdir, "B5QS2PortC.lean"), blockC, A_IMP + "\n")
wr(os.path.join(outdir, "B5QS2PortD.lean"), blockD, A_IMP + "\n")
E_IMP = A_IMP + "\nimport LeanReceipts.B5QS2PortA\nimport LeanReceipts.B5QS2PortB\nimport LeanReceipts.B5QS2PortC\nimport LeanReceipts.B5QS2PortD\n\n"
wr(os.path.join(outdir, "B5QS2PortE.lean"), blockE, E_IMP)
