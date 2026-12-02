"""Generate Chunk12.lean v3: explicit And-nesting in statement and proof (no notation ambiguity)."""
from pathlib import Path

def and_nest(names):
    t = names[-1]
    for x in reversed(names[:-1]):
        t = f"And {x} ({t})"
    return t

def brack_nest(names):
    t = names[-1]
    for x in reversed(names[:-1]):
        t = f"⟨{x}, {t}⟩"
    return t

chunks = [f"chunk12_{c}" for c in range(16)]

lines = []
lines.append("import LeanReceipts.Basic")
lines.append("")
lines.append("/-! ### The n=12 antichecker by CHUNKED certification (the memory fix) -/")
lines.append("")
lines.append("/-- 16 independent chunk theorems of 2^16 = 65,536 balanced checks each (the size profile")
lines.append("that passed at n=10); the kernel reclaims memory between chunk checks; the final receipt is")
lines.append("the explicitly-nested conjunction of the 16 chunk proofs - nothing re-evaluated. 16 x 65,536 =")
lines.append("2^20 covers all 3^12 = 531,441 patterns (excess j >= 3^12 repeat patterns mod 3^12 - harmless). -/")
lines.append("")
for c, nm in enumerate(chunks):
    lines.append("set_option maxHeartbeats 1000000000 in")
    lines.append("set_option maxRecDepth 200000 in")
    lines.append(f"theorem {nm} : allPat12 16 ({c} * 65536) = true := by rfl")
lines.append("")
lines.append(f"theorem antichecker12 : {and_nest(chunks)} :=")
lines.append(f"  {brack_nest(chunks)}")
lines.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Chunk12.lean').write_text(chr(10).join(lines), encoding='utf-8')
print("Chunk12.lean v3 written (explicit And nesting)")
