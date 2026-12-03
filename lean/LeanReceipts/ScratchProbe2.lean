import LeanReceipts.Statement

#eval satOfBits (List.replicate 8 false)
#eval satOfBits [false, true, false, false, false, false, false, false]
#eval satOfBits [true, false, false, false, false, false, false, false]
#eval satOfBits [true, false, true, false, false, true, false, false]
#eval satOfBits [true, false, true, false, false, false, false, false]
#eval satOfBits [false, true, true, false, false, false, false, false]
#eval satOfBits [true, false, false, false, false, false, false, true]
#eval satOfBits [true, false, true, false, true, false, false, false]
#eval satOfBits [true, true, true, false, false, false, true, false]
#eval satOfBits [true, true, true, false, true, true, false, false]
#eval satOfBits [true, true, true, false, false, false, false, false]
#eval (A5.map satOfBits)
#eval (Cert5.map satOfBits)
#eval (A5.map List.length)
#eval (Cert5.map List.length)
