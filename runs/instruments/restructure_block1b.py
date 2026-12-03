import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")
head = s[: s.find("theorem dualMass_map_adjustOne")]

tail = '''theorem dualMass_map_adjustOne (demote : List (List Bool))
    (promote : List (List Bool \u00d7 Nat)) (l : List (List Bool \u00d7 Nat)) :
    ((dualMass (l.map (adjustOne demote promote))) : Int)
      + totalDelta demote promote l = (dualMass l : Int) := by
  induction l with
  | nil => simp [dualMass, totalDelta]
  | cons x tl ih =>
    simp only [dualMass, List.map_cons, List.foldl_append, List.foldl_cons,
      totalDelta, Nat.zero_add, Int.zero_add] at *
    have hc := foldl_mass_gen tl x.snd
    have hd2 := foldl_mass_gen (tl.map (adjustOne demote promote))
      (adjustOne demote promote x).snd
    have he := foldl_int_gen (fun x => adjustDelta demote promote x) tl
      (adjustDelta demote promote x)
    omega

end Dual
'''
p.write_text(head + tail, encoding="utf-8")
print("the tail rewritten: dualMass_map_adjustOne (with the haves) + end Dual")
