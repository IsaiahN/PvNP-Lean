import LeanReceipts.B5QUcertSmall

/- B5QUCB62Probe: the (6,2) leg's route-1 probe, LABELED (the redo of the
ambiguous ucert_bounded_62probe.log: every line carries its own label).
The probe: the emitted (F)-class's FIRST pair (0, 577) - head census index 0,
rest class index 577 - as a Bool-level existence check for a cert-correct
census-product pair at the (6,2) window. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

-- the witness pair, spelled exactly as Fpair6s2 (0, 577) builds it
#eval "PROBE62A_headidx_getD: " ++ toString (F6s2idx.getD 0 (0, 0))
#eval "PROBE62B_Fclass_len: " ++ toString (F6s2idx.length)
#eval "PROBE62C_compat6_0_577: " ++ toString (compat6 0 577)
#eval "PROBE62D_pFire6_0_577: " ++ toString (pFire6 0 577)
#eval "PROBE62E_richSize_rest577: " ++
  toString (richSize (restOf6s2 (atP restIdx6s2 577)))
#eval "PROBE62F_pair_certcorrect_5pts: " ++
  toString ((List.range 5).all (fun k =>
    evalRich (pairCirc (atG censusClass6 0) (restOf6s2 (atP restIdx6s2 577)))
      (cert6s2.getD k []) == atB certLab6 k))
#eval "PROBE62G_pair_fires_at_p6: " ++
  toString (evalRich (pairCirc (atG censusClass6 0) (restOf6s2 (atP restIdx6s2 577))) p6)
#eval "PROBE62H_satOfBits_p6: " ++ toString (satOfBits p6)
#eval "PROBE62I_head0_in_census: " ++
  toString (decide (0 < censusClass6.length))
#eval "PROBE62J_rest577_idx_len_ok: " ++
  toString (decide (577 < restIdx6s2.length))

end B5Q
