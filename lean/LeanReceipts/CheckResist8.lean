-- DIAGNOSTIC ONLY (not a proof): does the n=8 resistance datum evaluate to true?
-- Uses the already-built Block5qBase module (no expensive by-decide theorems).
import LeanReceipts.Block5qBase
open B5Q

def resist8s2_diag : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s2.getD k []) == atB certLab8s2 k)))

def resist8s3_diag : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s3.getD k []) == atB certLab8s3 k)))

#eval censusClass8.length
#eval resist8s2_diag
#eval resist8s3_diag
