import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")
assert "theorem foldl_int_gen" not in s, "already present"

anchor = "theorem dualMass_map_adjustOne"
i = s.find(anchor)
assert i >= 0
gen = '''/-- The Int-typed accumulator-general foldl (the totalDelta's arithmetic) -
PROVEN (run 346): both accumulator instances' ih rewrites. -/
theorem foldl_int_gen {\u03b1 : Type} (w : \u03b1 \u2192 Int) (l : List \u03b1) (a : Int) :
    List.foldl (fun acc x => acc + w x) a l =
      a + List.foldl (fun acc x => acc + w x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (a + w hd), ih (0 + w hd)]
    omega

'''
s = s[:i] + gen + s[i:]
p.write_text(s, encoding="utf-8")
print("foldl_int_gen inserted before its consumer")
