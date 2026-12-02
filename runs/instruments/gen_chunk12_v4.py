"""Generate Chunk12.lean v4: the assembly's And-chain over the PROPOSITIONS
(allPat12 16 (c * 65536) = true), with the chunk theorems as the And.intro proofs."""
from pathlib import Path

def prop_nest(k, fuel):
    t = f"allPat12 {fuel} ({(2**(20-fuel)-1)} * {2**fuel}) = true"
    for c in reversed(range(2**(20-fuel)-1)):
        t = f"And (allPat12 {fuel} ({c} * {2**fuel}) = true) ({t})"
    return t

def prop_nest2(fuel):
    n = 2 ** (20 - fuel)
    t = f"allPat12 {fuel} ({n-1} * {2**fuel}) = true"
    for c in reversed(range(n - 1)):
        t = f"And (allPat12 {fuel} ({c} * {2**fuel}) = true) ({t})"
    return t

def intro_nest2(fuel):
    n = 2 ** (20 - fuel)
    t = f"chunk12_{n-1}"
    for c in reversed(range(n - 1)):
        t = f"And.intro chunk12_{c} ({t})"
    return t

lines = []
lines.append("import LeanReceipts.Basic")
lines.append("")
lines.append("/-! ### The n=12 antichecker by CHUNKED certification (the memory fix) -/")
lines.append("")
lines.append("/-- 32 independent chunk theorems of 2^15 = 32,768 balanced checks each (well under the")
lines.append("n=10 memory profile); the kernel reclaims memory between chunk checks; the final receipt is")
lines.append("the explicitly-nested conjunction of the 32 chunk propositions, proven by And.intro over the")
lines.append("32 chunk proofs - nothing re-evaluated. 32 x 32,768 = 2^20 covers all 3^12 = 531,441 patterns")
lines.append("(excess j >= 3^12 repeat patterns mod 3^12 - harmless). -/")
lines.append("")
lines.append("def chunkCheck (c : Nat) : Bool := allPat12 15 (c * 32768)")
lines.append("")
for c in range(32):
    lines.append("set_option maxHeartbeats 1000000000 in")
    lines.append("set_option maxRecDepth 200000 in")
    lines.append(f"theorem chunk12_{c} : allPat12 15 ({c} * 32768) = true := by rfl")
lines.append("")
lines.append("set_option maxHeartbeats 100000000 in")
lines.append("theorem antichecker12 : " + prop_nest2(15) + " :=")
lines.append("  " + intro_nest2(15))
lines.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Chunk12.lean').write_text(chr(10).join(lines) + chr(10), encoding='utf-8')
print("Chunk12.lean v4 written: 32 chunks (2^15 each) + proposition-conjunction assembly")
