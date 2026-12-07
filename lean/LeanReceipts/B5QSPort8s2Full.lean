import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QS2Datum8s2
import LeanReceipts.Block5q

/- B5QSPort8s2Full: THE 8s2 PORT (the 6s2 PortE pattern; Run 759's
port-supply plan): the hypothesis-form receipts in Block5q supplied with
the MINT'S CERTIFIED DATUM (`ProdDodgeFree8s2_proof` — statement-for-
statement Block5q's own def). THE WINDOW LIFTS STAY HYPOTHESES exactly
as in the 6s2 _full pair — the named load, never glossed. The tautological
landed scanPred8s2 is NOT in this file's import closure (the re-point law).
NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The datum's supplied form (the mint's certified proof as the port's
own receipt — the composition consumes this). -/
theorem prodDodgeFree8s2_supplied : ProdDodgeFree8s2 :=
  ProdDodgeFree8s2_proof

/-- The fragment misclassification at the 8s2 window, supplied. -/
theorem misclassAtPF_vacuous_win8s2_full
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) :
    MisclassAtPF cert8s2 2 2 8 p8 :=
  misclassAtPF_vacuous_win8s2 ProdDodgeFree8s2_proof hlift2

/-- routeB_win8_s2 — the rung-2-to-3 step at the window, supplied. -/
theorem routeB_win8_s2_full (hcert2 : B5F.CertInvAC0 2 2 8 cert8s2)
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) :
    B5F.CertInvAC0 3 2 8 (cert8s2 ++ [p8]) :=
  routeB_win8_s2 hcert2 ProdDodgeFree8s2_proof hlift2

/-- The track's rung-2-to-3 invariant at the window, supplied. -/
theorem trackInvAC0_win8_s2_full (hcert2 : B5F.CertInvAC0 2 2 8 cert8s2)
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) :
    TrackInvAC0 3 :=
  trackInvAC0_win8_s2 hcert2 ProdDodgeFree8s2_proof hlift2

end B5Q
