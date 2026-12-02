"""Generate Chunk12.lean v2: the final assembly is a conjunction of the 16 chunk PROOFS
(nothing re-evaluated); each chunk is an independent 2^16-check theorem."""
from pathlib import Path

lines = []
lines.append("import LeanReceipts.Basic")
lines.append("")
lines.append("/-! ### The n=12 antichecker by CHUNKED certification (the memory fix)")
lines.append("")
lines.append("The single 2^20-check theorem died by bad_alloc (the kernel retains the pending reduction")
lines.append("state of the whole && chain). The fix: 16 independent chunk theorems of 2^16 = 65,536 balanced")
lines.append("checks each (EXACTLY the size profile that passed at n=10) - the kernel reclaims memory between")
lines.append("chunk checks - and the final receipt is the CONJUNCTION of the 16 chunk proofs (nothing")
lines.append("re-evaluated). 16 x 65,536 = 2^20 covers all 3^12 = 531,441 patterns (excess j >= 3^12 repeat")
lines.append("patterns mod 3^12 - harmless). -}")
lines.append("")
for c in range(16):
    lines.append("set_option maxHeartbeats 1000000000 in")
    lines.append("set_option maxRecDepth 200000 in")
    lines.append(f"theorem chunk12_{c} : allPat12 16 ({c} * 65536) = true := by rfl")
lines.append("")
lines.append("/-- The full n=12 receipt: the conjunction of the 16 chunk proofs. Each chunk covers indices")
lines.append("[c*2^16, (c+1)*2^16), together [0, 2^20) - every 3^12 pattern (with harmless repeats). -/")
lines.append("theorem antichecker12 :")
lines.append("  chunk12_0 ∧ chunk12_1 ∧ chunk12_2 ∧ chunk12_3 ∧ chunk12_4 ∧ chunk12_5 ∧ chunk12_6 ∧ chunk12_7 ∧")
lines.append("  chunk12_8 ∧ chunk12_9 ∧ chunk12_10 ∧ chunk12_11 ∧ chunk12_12 ∧ chunk12_13 ∧ chunk12_14 ∧ chunk12_15 := by")
lines.append("  exact ⟨chunk12_0, ⟨chunk12_1, ⟨chunk12_2, ⟨chunk12_3, ⟨chunk12_4, ⟨chunk12_5, ⟨chunk12_6, chunk12_7,")
lines.append("  ⟨chunk12_8, ⟨chunk12_9, ⟨chunk12_10, ⟨chunk12_11, ⟨chunk12_12, ⟨chunk12_13, ⟨chunk12_14, chunk12_15⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩")
lines.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Chunk12.lean').write_text(chr(10).join(lines), encoding='utf-8')
print("Chunk12.lean v2 written: 16 chunk theorems + proof-conjunction assembly")
