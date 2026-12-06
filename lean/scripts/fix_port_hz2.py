import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortA.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# remove the misplaced hz/hz2 blocks (the hz before headSigOk6_extract; the
# hz2 before restSigOk6s2_extract)
out = []
i = 0
while i < len(lines):
    l = lines[i]
    if l.strip().startswith("have hz : (zipW censusClass6"):
        # skip until the headSigOk6_true value line
        while i < len(lines) and lines[i].strip() != "headSigOk6_true":
            i += 1
        i += 1
        continue
    if l.strip().startswith("have hz2 : (zipW restIdx6s2"):
        while i < len(lines) and lines[i].strip() != "restSigOk6s2_true":
            i += 1
        i += 1
        continue
    out.append(l)
    i += 1
lines = out

# insert hz INSIDE headSigOk6_extract's proof (after its ':= by' line)
idx = next(i for i, l in enumerate(lines) if l.startswith("theorem headSigOk6_extract"))
j = idx
while not lines[j].rstrip().endswith(":= by"):
    j += 1
hz = [
    "  have hz : (zipW censusClass6 headSig6).all",
    "      (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&",
    "        ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&",
    "        ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&",
    "        ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&",
    "        ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&",
    "        (e.2.getD 5 false == midEvalR e.1 p6)))))) = true :=",
    "    headSigOk6_true",
]
lines = lines[:j+1] + hz + lines[j+1:]

# insert hz2 INSIDE restSigOk6s2_extract's proof
idx2 = next(i for i, l in enumerate(lines) if l.startswith("theorem restSigOk6s2_extract"))
j2 = idx2
while not lines[j2].rstrip().endswith(":= by"):
    j2 += 1
hz2 = [
    "  have hz2 : (zipW restIdx6s2 restSig6s2).all",
    "      (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&",
    "        ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&",
    "        ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&",
    "        ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&",
    "        ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&",
    "        (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true :=",
    "    restSigOk6s2_true",
]
lines = lines[:j2+1] + hz2 + lines[j2+1:]

open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print("hz/hz2 inserted inside the proof bodies")
