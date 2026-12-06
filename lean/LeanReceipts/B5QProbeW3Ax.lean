import LeanReceipts.B5QProbeW3Run

/- B5QProbeW3Ax: THE AXIOM AUDIT for the width-boundary falsifier probe's
counterexhibit (B5QProbeW3Run). #print axioms on EVERY new theorem. The
target norm: [propext, Quot.sound] or the campaign's certified norm
[propext, Classical.choice, Quot.sound]; anything beyond is named. -/

namespace B5Q

open B5F B5J B5L Step

#print axioms probeW3_g_supp_len
#print axioms probeW3_pair_gates
#print axioms probeW3_check_true
#print axioms probeW3_defeats
#print axioms probeW3_silent
#print axioms probeW3_support3
#print axioms probeW3_width6
#print axioms falsifierW3_exhibited
#print axioms probeW3_refuted
#print axioms probeW3_exhibit_not_supp2
#print axioms probeW3_g_not_census
#print axioms probeW3_rest_not_restClass6s3

/-- The verdict as a single named theorem (the probe's outcome): ProbeW3 is
FALSE, exhibited constructively. -/
theorem probeW3_verdict : ProbeW3 ↔ False :=
  ⟨probeW3_refuted, False.elim⟩

#print axioms probeW3_verdict

end B5Q
