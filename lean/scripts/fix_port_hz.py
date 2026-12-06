import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortA.lean"
t = open(p, encoding="utf-8").read()

# the head extract: headSigOk6_true -> the unfolded hz (all_extract's l is
# explicit; the h arg must have the l.all form syntactically)
old = """    (zipW censusClass6 headSig6) headSigOk6_true
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)"""
new = """    (zipW censusClass6 headSig6) hz
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)"""
assert old in t, "head extract miss"
t = t.replace(old, new, 1)
hz = """  have hz : (zipW censusClass6 headSig6).all
      (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
        ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
        ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
        ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
        ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
        (e.2.getD 5 false == midEvalR e.1 p6)))))) = true :=
    headSigOk6_true
"""
anchor = "theorem headSigOk6_extract"
i = t.find(anchor)
assert i >= 0
t = t[:i] + hz + t[i:]

# the rest extract: restSigOk6s2_true -> the unfolded hz
old2 = """    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)"""
new2 = """    (zipW restIdx6s2 restSig6s2) hz2
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)"""
assert old2 in t, "rest extract miss"
t = t.replace(old2, new2, 1)
hz2 = """  have hz2 : (zipW restIdx6s2 restSig6s2).all
      (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
        ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
        ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
        ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
        ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
        (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true :=
    restSigOk6s2_true
"""
anchor2 = "theorem restSigOk6s2_extract"
i2 = t.find(anchor2)
assert i2 >= 0
t = t[:i2] + hz2 + t[i2:]

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("both extracts: the unfolded hz/hz2")

# E: the imports-first rebuild
pe = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortE.lean"
te = open(pe, encoding="utf-8").read()
i = te.find("theorem prodDodgeFree6s2_sig")
assert i >= 0
body = te[i:]
hdr = """import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QS2PortA

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

"""
open(pe, "w", encoding="utf-8", newline="\n").write(hdr + body + "\nend B5Q\n")
print("B5QS2PortE rebuilt (the imports first)")
