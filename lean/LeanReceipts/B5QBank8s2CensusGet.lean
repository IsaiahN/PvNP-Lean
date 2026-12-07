import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QBank8s2Rows

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/- B5QBank8s2CensusGet: the census gate's row-to-distinct-index identity
(the slice-head bridge's decides): each concrete census gate's row
equals the banked distinct-census-rows' entry at its Python-computed
distinct index, plus the dispatched applicate over the census length.
NO P VS NP CLAIM. -/

/-- The census gate's distinct index (the Python-computed d-map). -/
def censusDidxOf : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | 17 => 17
  | 18 => 18
  | 19 => 19
  | 20 => 17
  | 21 => 20
  | 22 => 21
  | 23 => 0
  | 24 => 22
  | 25 => 23
  | 26 => 0
  | 27 => 24
  | 28 => 25
  | 29 => 17
  | 30 => 26
  | 31 => 27
  | 32 => 28
  | 33 => 29
  | 34 => 30
  | 35 => 31
  | 36 => 32
  | 37 => 8
  | 38 => 9
  | 39 => 33
  | 40 => 11
  | 41 => 12
  | 42 => 34
  | 43 => 35
  | 44 => 36
  | 45 => 37
  | 46 => 38
  | 47 => 39
  | 48 => 40
  | 49 => 41
  | 50 => 42
  | 51 => 43
  | 52 => 44
  | 53 => 45
  | 54 => 9
  | 55 => 46
  | 56 => 47
  | 57 => 48
  | 58 => 49
  | 59 => 25
  | 60 => 50
  | 61 => 51
  | 62 => 27
  | 63 => 49
  | 64 => 50
  | 65 => 52
  | 66 => 27
  | 67 => 53
  | 68 => 54
  | 69 => 55
  | 70 => 8
  | 71 => 9
  | 72 => 46
  | 73 => 12
  | 74 => 56
  | 75 => 57
  | 76 => 58
  | 77 => 59
  | 78 => 60
  | 79 => 61
  | 80 => 62
  | 81 => 63
  | 82 => 64
  | 83 => 61
  | 84 => 65
  | 85 => 27
  | 86 => 66
  | 87 => 67
  | 88 => 45
  | 89 => 9
  | 90 => 47
  | 91 => 12
  | 92 => 68
  | 93 => 69
  | 94 => 70
  | 95 => 71
  | 96 => 72
  | 97 => 73
  | 98 => 74
  | 99 => 75
  | 100 => 76
  | 101 => 77
  | 102 => 78
  | 103 => 27
  | 104 => 79
  | 105 => 27
  | 106 => 80
  | 107 => 45
  | 108 => 46
  | 109 => 47
  | 110 => 12
  | 111 => 48
  | 112 => 81
  | 113 => 25
  | 114 => 82
  | 115 => 83
  | 116 => 27
  | 117 => 81
  | 118 => 82
  | 119 => 84
  | 120 => 27
  | 121 => 85
  | 122 => 27
  | 123 => 86
  | 124 => 27
  | 125 => 87
  | 126 => 27
  | 127 => 9
  | 128 => 46
  | 129 => 88
  | 130 => 12
  | 131 => 89
  | 132 => 90
  | 133 => 91
  | 134 => 92
  | 135 => 93
  | 136 => 94
  | 137 => 95
  | 138 => 96
  | 139 => 97
  | 140 => 94
  | 141 => 98
  | 142 => 27
  | 143 => 99
  | 144 => 94
  | 145 => 100
  | 146 => 27
  | 147 => 101
  | 148 => 27
  | 149 => 0
  | 150 => 80
  | 151 => 0
  | 152 => 67
  | 153 => 21
  | 154 => 102
  | 155 => 0
  | 156 => 44
  | 157 => 21
  | 158 => 103
  | 159 => 8
  | 160 => 104
  | 161 => 21
  | 162 => 105
  | 163 => 45
  | 164 => 106
  | 165 => 107
  | 166 => 108
  | 167 => 50
  | 168 => 109
  | 169 => 71
  | 170 => 82
  | 171 => 0
  | 172 => 66
  | 173 => 0
  | 174 => 54
  | 175 => 0
  | 176 => 43
  | 177 => 0
  | 178 => 31
  | 179 => 9
  | 180 => 110
  | 181 => 0
  | 182 => 6
  | 183 => 9
  | 184 => 15
  | 185 => 110
  | 186 => 36
  | 187 => 50
  | 188 => 59
  | 189 => 71
  | 190 => 92
  | 191 => 101
  | 192 => 0
  | 193 => 53
  | 194 => 0
  | 195 => 42
  | 196 => 111
  | 197 => 112
  | 198 => 113
  | 199 => 114
  | 200 => 115
  | 201 => 116
  | 202 => 46
  | 203 => 117
  | 204 => 118
  | 205 => 119
  | 206 => 50
  | 207 => 59
  | 208 => 82
  | 209 => 92
  | 210 => 100
  | 211 => 87
  | 212 => 0
  | 213 => 41
  | 214 => 120
  | 215 => 121
  | 216 => 122
  | 217 => 123
  | 218 => 120
  | 219 => 124
  | 220 => 47
  | 221 => 125
  | 222 => 126
  | 223 => 127
  | 224 => 50
  | 225 => 71
  | 226 => 82
  | 227 => 96
  | 228 => 128
  | 229 => 86
  | 230 => 79
  | 231 => 0
  | 232 => 28
  | 233 => 12
  | 234 => 129
  | 235 => 0
  | 236 => 3
  | 237 => 12
  | 238 => 15
  | 239 => 129
  | 240 => 36
  | 241 => 59
  | 242 => 71
  | 243 => 82
  | 244 => 92
  | 245 => 98
  | 246 => 85
  | 247 => 78
  | 248 => 65
  | 249 => 130
  | 250 => 131
  | 251 => 132
  | 252 => 133
  | 253 => 48
  | 254 => 134
  | 255 => 135
  | 256 => 50
  | 257 => 136
  | 258 => 137
  | 259 => 82
  | 260 => 96
  | 261 => 138
  | 262 => 84
  | 263 => 139
  | 264 => 140
  | 265 => 52
  | 266 => 0
  | 267 => 1
  | 268 => 14
  | 269 => 15
  | 270 => 141
  | 271 => 27
  | 272 => 142
  | 273 => 143
  | 274 => 27
  | 275 => 94
  | 276 => 144
  | 277 => 14
  | 278 => 145
  | 279 => 146
  | 280 => 14
  | 281 => 147
  | 282 => 25
  | 283 => 17
  | 284 => 148
  | 285 => 50
  | 286 => 136
  | 287 => 149
  | 288 => 82
  | 289 => 96
  | 290 => 150
  | 291 => 83
  | 292 => 151
  | 293 => 152
  | 294 => 51
  | 295 => 153
  | 296 => 26
  | 297 => 27
  | _ => 0

theorem censusRowGetD_0 : censusRow8s2 (atG censusClass8 0) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_1 : censusRow8s2 (atG censusClass8 1) = censusRows8s2DLit.getD 1 [] := by decide

theorem censusRowGetD_2 : censusRow8s2 (atG censusClass8 2) = censusRows8s2DLit.getD 2 [] := by decide

theorem censusRowGetD_3 : censusRow8s2 (atG censusClass8 3) = censusRows8s2DLit.getD 3 [] := by decide

theorem censusRowGetD_4 : censusRow8s2 (atG censusClass8 4) = censusRows8s2DLit.getD 4 [] := by decide

theorem censusRowGetD_5 : censusRow8s2 (atG censusClass8 5) = censusRows8s2DLit.getD 5 [] := by decide

theorem censusRowGetD_6 : censusRow8s2 (atG censusClass8 6) = censusRows8s2DLit.getD 6 [] := by decide

theorem censusRowGetD_7 : censusRow8s2 (atG censusClass8 7) = censusRows8s2DLit.getD 7 [] := by decide

theorem censusRowGetD_8 : censusRow8s2 (atG censusClass8 8) = censusRows8s2DLit.getD 8 [] := by decide

theorem censusRowGetD_9 : censusRow8s2 (atG censusClass8 9) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_10 : censusRow8s2 (atG censusClass8 10) = censusRows8s2DLit.getD 10 [] := by decide

theorem censusRowGetD_11 : censusRow8s2 (atG censusClass8 11) = censusRows8s2DLit.getD 11 [] := by decide

theorem censusRowGetD_12 : censusRow8s2 (atG censusClass8 12) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_13 : censusRow8s2 (atG censusClass8 13) = censusRows8s2DLit.getD 13 [] := by decide

theorem censusRowGetD_14 : censusRow8s2 (atG censusClass8 14) = censusRows8s2DLit.getD 14 [] := by decide

theorem censusRowGetD_15 : censusRow8s2 (atG censusClass8 15) = censusRows8s2DLit.getD 15 [] := by decide

theorem censusRowGetD_16 : censusRow8s2 (atG censusClass8 16) = censusRows8s2DLit.getD 16 [] := by decide

theorem censusRowGetD_17 : censusRow8s2 (atG censusClass8 17) = censusRows8s2DLit.getD 17 [] := by decide

theorem censusRowGetD_18 : censusRow8s2 (atG censusClass8 18) = censusRows8s2DLit.getD 18 [] := by decide

theorem censusRowGetD_19 : censusRow8s2 (atG censusClass8 19) = censusRows8s2DLit.getD 19 [] := by decide

theorem censusRowGetD_20 : censusRow8s2 (atG censusClass8 20) = censusRows8s2DLit.getD 17 [] := by decide

theorem censusRowGetD_21 : censusRow8s2 (atG censusClass8 21) = censusRows8s2DLit.getD 20 [] := by decide

theorem censusRowGetD_22 : censusRow8s2 (atG censusClass8 22) = censusRows8s2DLit.getD 21 [] := by decide

theorem censusRowGetD_23 : censusRow8s2 (atG censusClass8 23) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_24 : censusRow8s2 (atG censusClass8 24) = censusRows8s2DLit.getD 22 [] := by decide

theorem censusRowGetD_25 : censusRow8s2 (atG censusClass8 25) = censusRows8s2DLit.getD 23 [] := by decide

theorem censusRowGetD_26 : censusRow8s2 (atG censusClass8 26) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_27 : censusRow8s2 (atG censusClass8 27) = censusRows8s2DLit.getD 24 [] := by decide

theorem censusRowGetD_28 : censusRow8s2 (atG censusClass8 28) = censusRows8s2DLit.getD 25 [] := by decide

theorem censusRowGetD_29 : censusRow8s2 (atG censusClass8 29) = censusRows8s2DLit.getD 17 [] := by decide

theorem censusRowGetD_30 : censusRow8s2 (atG censusClass8 30) = censusRows8s2DLit.getD 26 [] := by decide

theorem censusRowGetD_31 : censusRow8s2 (atG censusClass8 31) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_32 : censusRow8s2 (atG censusClass8 32) = censusRows8s2DLit.getD 28 [] := by decide

theorem censusRowGetD_33 : censusRow8s2 (atG censusClass8 33) = censusRows8s2DLit.getD 29 [] := by decide

theorem censusRowGetD_34 : censusRow8s2 (atG censusClass8 34) = censusRows8s2DLit.getD 30 [] := by decide

theorem censusRowGetD_35 : censusRow8s2 (atG censusClass8 35) = censusRows8s2DLit.getD 31 [] := by decide

theorem censusRowGetD_36 : censusRow8s2 (atG censusClass8 36) = censusRows8s2DLit.getD 32 [] := by decide

theorem censusRowGetD_37 : censusRow8s2 (atG censusClass8 37) = censusRows8s2DLit.getD 8 [] := by decide

theorem censusRowGetD_38 : censusRow8s2 (atG censusClass8 38) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_39 : censusRow8s2 (atG censusClass8 39) = censusRows8s2DLit.getD 33 [] := by decide

theorem censusRowGetD_40 : censusRow8s2 (atG censusClass8 40) = censusRows8s2DLit.getD 11 [] := by decide

theorem censusRowGetD_41 : censusRow8s2 (atG censusClass8 41) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_42 : censusRow8s2 (atG censusClass8 42) = censusRows8s2DLit.getD 34 [] := by decide

theorem censusRowGetD_43 : censusRow8s2 (atG censusClass8 43) = censusRows8s2DLit.getD 35 [] := by decide

theorem censusRowGetD_44 : censusRow8s2 (atG censusClass8 44) = censusRows8s2DLit.getD 36 [] := by decide

theorem censusRowGetD_45 : censusRow8s2 (atG censusClass8 45) = censusRows8s2DLit.getD 37 [] := by decide

theorem censusRowGetD_46 : censusRow8s2 (atG censusClass8 46) = censusRows8s2DLit.getD 38 [] := by decide

theorem censusRowGetD_47 : censusRow8s2 (atG censusClass8 47) = censusRows8s2DLit.getD 39 [] := by decide

theorem censusRowGetD_48 : censusRow8s2 (atG censusClass8 48) = censusRows8s2DLit.getD 40 [] := by decide

theorem censusRowGetD_49 : censusRow8s2 (atG censusClass8 49) = censusRows8s2DLit.getD 41 [] := by decide

theorem censusRowGetD_50 : censusRow8s2 (atG censusClass8 50) = censusRows8s2DLit.getD 42 [] := by decide

theorem censusRowGetD_51 : censusRow8s2 (atG censusClass8 51) = censusRows8s2DLit.getD 43 [] := by decide

theorem censusRowGetD_52 : censusRow8s2 (atG censusClass8 52) = censusRows8s2DLit.getD 44 [] := by decide

theorem censusRowGetD_53 : censusRow8s2 (atG censusClass8 53) = censusRows8s2DLit.getD 45 [] := by decide

theorem censusRowGetD_54 : censusRow8s2 (atG censusClass8 54) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_55 : censusRow8s2 (atG censusClass8 55) = censusRows8s2DLit.getD 46 [] := by decide

theorem censusRowGetD_56 : censusRow8s2 (atG censusClass8 56) = censusRows8s2DLit.getD 47 [] := by decide

theorem censusRowGetD_57 : censusRow8s2 (atG censusClass8 57) = censusRows8s2DLit.getD 48 [] := by decide

theorem censusRowGetD_58 : censusRow8s2 (atG censusClass8 58) = censusRows8s2DLit.getD 49 [] := by decide

theorem censusRowGetD_59 : censusRow8s2 (atG censusClass8 59) = censusRows8s2DLit.getD 25 [] := by decide

theorem censusRowGetD_60 : censusRow8s2 (atG censusClass8 60) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_61 : censusRow8s2 (atG censusClass8 61) = censusRows8s2DLit.getD 51 [] := by decide

theorem censusRowGetD_62 : censusRow8s2 (atG censusClass8 62) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_63 : censusRow8s2 (atG censusClass8 63) = censusRows8s2DLit.getD 49 [] := by decide

theorem censusRowGetD_64 : censusRow8s2 (atG censusClass8 64) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_65 : censusRow8s2 (atG censusClass8 65) = censusRows8s2DLit.getD 52 [] := by decide

theorem censusRowGetD_66 : censusRow8s2 (atG censusClass8 66) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_67 : censusRow8s2 (atG censusClass8 67) = censusRows8s2DLit.getD 53 [] := by decide

theorem censusRowGetD_68 : censusRow8s2 (atG censusClass8 68) = censusRows8s2DLit.getD 54 [] := by decide

theorem censusRowGetD_69 : censusRow8s2 (atG censusClass8 69) = censusRows8s2DLit.getD 55 [] := by decide

theorem censusRowGetD_70 : censusRow8s2 (atG censusClass8 70) = censusRows8s2DLit.getD 8 [] := by decide

theorem censusRowGetD_71 : censusRow8s2 (atG censusClass8 71) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_72 : censusRow8s2 (atG censusClass8 72) = censusRows8s2DLit.getD 46 [] := by decide

theorem censusRowGetD_73 : censusRow8s2 (atG censusClass8 73) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_74 : censusRow8s2 (atG censusClass8 74) = censusRows8s2DLit.getD 56 [] := by decide

theorem censusRowGetD_75 : censusRow8s2 (atG censusClass8 75) = censusRows8s2DLit.getD 57 [] := by decide

theorem censusRowGetD_76 : censusRow8s2 (atG censusClass8 76) = censusRows8s2DLit.getD 58 [] := by decide

theorem censusRowGetD_77 : censusRow8s2 (atG censusClass8 77) = censusRows8s2DLit.getD 59 [] := by decide

theorem censusRowGetD_78 : censusRow8s2 (atG censusClass8 78) = censusRows8s2DLit.getD 60 [] := by decide

theorem censusRowGetD_79 : censusRow8s2 (atG censusClass8 79) = censusRows8s2DLit.getD 61 [] := by decide

theorem censusRowGetD_80 : censusRow8s2 (atG censusClass8 80) = censusRows8s2DLit.getD 62 [] := by decide

theorem censusRowGetD_81 : censusRow8s2 (atG censusClass8 81) = censusRows8s2DLit.getD 63 [] := by decide

theorem censusRowGetD_82 : censusRow8s2 (atG censusClass8 82) = censusRows8s2DLit.getD 64 [] := by decide

theorem censusRowGetD_83 : censusRow8s2 (atG censusClass8 83) = censusRows8s2DLit.getD 61 [] := by decide

theorem censusRowGetD_84 : censusRow8s2 (atG censusClass8 84) = censusRows8s2DLit.getD 65 [] := by decide

theorem censusRowGetD_85 : censusRow8s2 (atG censusClass8 85) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_86 : censusRow8s2 (atG censusClass8 86) = censusRows8s2DLit.getD 66 [] := by decide

theorem censusRowGetD_87 : censusRow8s2 (atG censusClass8 87) = censusRows8s2DLit.getD 67 [] := by decide

theorem censusRowGetD_88 : censusRow8s2 (atG censusClass8 88) = censusRows8s2DLit.getD 45 [] := by decide

theorem censusRowGetD_89 : censusRow8s2 (atG censusClass8 89) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_90 : censusRow8s2 (atG censusClass8 90) = censusRows8s2DLit.getD 47 [] := by decide

theorem censusRowGetD_91 : censusRow8s2 (atG censusClass8 91) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_92 : censusRow8s2 (atG censusClass8 92) = censusRows8s2DLit.getD 68 [] := by decide

theorem censusRowGetD_93 : censusRow8s2 (atG censusClass8 93) = censusRows8s2DLit.getD 69 [] := by decide

theorem censusRowGetD_94 : censusRow8s2 (atG censusClass8 94) = censusRows8s2DLit.getD 70 [] := by decide

theorem censusRowGetD_95 : censusRow8s2 (atG censusClass8 95) = censusRows8s2DLit.getD 71 [] := by decide

theorem censusRowGetD_96 : censusRow8s2 (atG censusClass8 96) = censusRows8s2DLit.getD 72 [] := by decide

theorem censusRowGetD_97 : censusRow8s2 (atG censusClass8 97) = censusRows8s2DLit.getD 73 [] := by decide

theorem censusRowGetD_98 : censusRow8s2 (atG censusClass8 98) = censusRows8s2DLit.getD 74 [] := by decide

theorem censusRowGetD_99 : censusRow8s2 (atG censusClass8 99) = censusRows8s2DLit.getD 75 [] := by decide

theorem censusRowGetD_100 : censusRow8s2 (atG censusClass8 100) = censusRows8s2DLit.getD 76 [] := by decide

theorem censusRowGetD_101 : censusRow8s2 (atG censusClass8 101) = censusRows8s2DLit.getD 77 [] := by decide

theorem censusRowGetD_102 : censusRow8s2 (atG censusClass8 102) = censusRows8s2DLit.getD 78 [] := by decide

theorem censusRowGetD_103 : censusRow8s2 (atG censusClass8 103) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_104 : censusRow8s2 (atG censusClass8 104) = censusRows8s2DLit.getD 79 [] := by decide

theorem censusRowGetD_105 : censusRow8s2 (atG censusClass8 105) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_106 : censusRow8s2 (atG censusClass8 106) = censusRows8s2DLit.getD 80 [] := by decide

theorem censusRowGetD_107 : censusRow8s2 (atG censusClass8 107) = censusRows8s2DLit.getD 45 [] := by decide

theorem censusRowGetD_108 : censusRow8s2 (atG censusClass8 108) = censusRows8s2DLit.getD 46 [] := by decide

theorem censusRowGetD_109 : censusRow8s2 (atG censusClass8 109) = censusRows8s2DLit.getD 47 [] := by decide

theorem censusRowGetD_110 : censusRow8s2 (atG censusClass8 110) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_111 : censusRow8s2 (atG censusClass8 111) = censusRows8s2DLit.getD 48 [] := by decide

theorem censusRowGetD_112 : censusRow8s2 (atG censusClass8 112) = censusRows8s2DLit.getD 81 [] := by decide

theorem censusRowGetD_113 : censusRow8s2 (atG censusClass8 113) = censusRows8s2DLit.getD 25 [] := by decide

theorem censusRowGetD_114 : censusRow8s2 (atG censusClass8 114) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_115 : censusRow8s2 (atG censusClass8 115) = censusRows8s2DLit.getD 83 [] := by decide

theorem censusRowGetD_116 : censusRow8s2 (atG censusClass8 116) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_117 : censusRow8s2 (atG censusClass8 117) = censusRows8s2DLit.getD 81 [] := by decide

theorem censusRowGetD_118 : censusRow8s2 (atG censusClass8 118) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_119 : censusRow8s2 (atG censusClass8 119) = censusRows8s2DLit.getD 84 [] := by decide

theorem censusRowGetD_120 : censusRow8s2 (atG censusClass8 120) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_121 : censusRow8s2 (atG censusClass8 121) = censusRows8s2DLit.getD 85 [] := by decide

theorem censusRowGetD_122 : censusRow8s2 (atG censusClass8 122) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_123 : censusRow8s2 (atG censusClass8 123) = censusRows8s2DLit.getD 86 [] := by decide

theorem censusRowGetD_124 : censusRow8s2 (atG censusClass8 124) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_125 : censusRow8s2 (atG censusClass8 125) = censusRows8s2DLit.getD 87 [] := by decide

theorem censusRowGetD_126 : censusRow8s2 (atG censusClass8 126) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_127 : censusRow8s2 (atG censusClass8 127) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_128 : censusRow8s2 (atG censusClass8 128) = censusRows8s2DLit.getD 46 [] := by decide

theorem censusRowGetD_129 : censusRow8s2 (atG censusClass8 129) = censusRows8s2DLit.getD 88 [] := by decide

theorem censusRowGetD_130 : censusRow8s2 (atG censusClass8 130) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_131 : censusRow8s2 (atG censusClass8 131) = censusRows8s2DLit.getD 89 [] := by decide

theorem censusRowGetD_132 : censusRow8s2 (atG censusClass8 132) = censusRows8s2DLit.getD 90 [] := by decide

theorem censusRowGetD_133 : censusRow8s2 (atG censusClass8 133) = censusRows8s2DLit.getD 91 [] := by decide

theorem censusRowGetD_134 : censusRow8s2 (atG censusClass8 134) = censusRows8s2DLit.getD 92 [] := by decide

theorem censusRowGetD_135 : censusRow8s2 (atG censusClass8 135) = censusRows8s2DLit.getD 93 [] := by decide

theorem censusRowGetD_136 : censusRow8s2 (atG censusClass8 136) = censusRows8s2DLit.getD 94 [] := by decide

theorem censusRowGetD_137 : censusRow8s2 (atG censusClass8 137) = censusRows8s2DLit.getD 95 [] := by decide

theorem censusRowGetD_138 : censusRow8s2 (atG censusClass8 138) = censusRows8s2DLit.getD 96 [] := by decide

theorem censusRowGetD_139 : censusRow8s2 (atG censusClass8 139) = censusRows8s2DLit.getD 97 [] := by decide

theorem censusRowGetD_140 : censusRow8s2 (atG censusClass8 140) = censusRows8s2DLit.getD 94 [] := by decide

theorem censusRowGetD_141 : censusRow8s2 (atG censusClass8 141) = censusRows8s2DLit.getD 98 [] := by decide

theorem censusRowGetD_142 : censusRow8s2 (atG censusClass8 142) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_143 : censusRow8s2 (atG censusClass8 143) = censusRows8s2DLit.getD 99 [] := by decide

theorem censusRowGetD_144 : censusRow8s2 (atG censusClass8 144) = censusRows8s2DLit.getD 94 [] := by decide

theorem censusRowGetD_145 : censusRow8s2 (atG censusClass8 145) = censusRows8s2DLit.getD 100 [] := by decide

theorem censusRowGetD_146 : censusRow8s2 (atG censusClass8 146) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_147 : censusRow8s2 (atG censusClass8 147) = censusRows8s2DLit.getD 101 [] := by decide

theorem censusRowGetD_148 : censusRow8s2 (atG censusClass8 148) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_149 : censusRow8s2 (atG censusClass8 149) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_150 : censusRow8s2 (atG censusClass8 150) = censusRows8s2DLit.getD 80 [] := by decide

theorem censusRowGetD_151 : censusRow8s2 (atG censusClass8 151) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_152 : censusRow8s2 (atG censusClass8 152) = censusRows8s2DLit.getD 67 [] := by decide

theorem censusRowGetD_153 : censusRow8s2 (atG censusClass8 153) = censusRows8s2DLit.getD 21 [] := by decide

theorem censusRowGetD_154 : censusRow8s2 (atG censusClass8 154) = censusRows8s2DLit.getD 102 [] := by decide

theorem censusRowGetD_155 : censusRow8s2 (atG censusClass8 155) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_156 : censusRow8s2 (atG censusClass8 156) = censusRows8s2DLit.getD 44 [] := by decide

theorem censusRowGetD_157 : censusRow8s2 (atG censusClass8 157) = censusRows8s2DLit.getD 21 [] := by decide

theorem censusRowGetD_158 : censusRow8s2 (atG censusClass8 158) = censusRows8s2DLit.getD 103 [] := by decide

theorem censusRowGetD_159 : censusRow8s2 (atG censusClass8 159) = censusRows8s2DLit.getD 8 [] := by decide

theorem censusRowGetD_160 : censusRow8s2 (atG censusClass8 160) = censusRows8s2DLit.getD 104 [] := by decide

theorem censusRowGetD_161 : censusRow8s2 (atG censusClass8 161) = censusRows8s2DLit.getD 21 [] := by decide

theorem censusRowGetD_162 : censusRow8s2 (atG censusClass8 162) = censusRows8s2DLit.getD 105 [] := by decide

theorem censusRowGetD_163 : censusRow8s2 (atG censusClass8 163) = censusRows8s2DLit.getD 45 [] := by decide

theorem censusRowGetD_164 : censusRow8s2 (atG censusClass8 164) = censusRows8s2DLit.getD 106 [] := by decide

theorem censusRowGetD_165 : censusRow8s2 (atG censusClass8 165) = censusRows8s2DLit.getD 107 [] := by decide

theorem censusRowGetD_166 : censusRow8s2 (atG censusClass8 166) = censusRows8s2DLit.getD 108 [] := by decide

theorem censusRowGetD_167 : censusRow8s2 (atG censusClass8 167) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_168 : censusRow8s2 (atG censusClass8 168) = censusRows8s2DLit.getD 109 [] := by decide

theorem censusRowGetD_169 : censusRow8s2 (atG censusClass8 169) = censusRows8s2DLit.getD 71 [] := by decide

theorem censusRowGetD_170 : censusRow8s2 (atG censusClass8 170) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_171 : censusRow8s2 (atG censusClass8 171) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_172 : censusRow8s2 (atG censusClass8 172) = censusRows8s2DLit.getD 66 [] := by decide

theorem censusRowGetD_173 : censusRow8s2 (atG censusClass8 173) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_174 : censusRow8s2 (atG censusClass8 174) = censusRows8s2DLit.getD 54 [] := by decide

theorem censusRowGetD_175 : censusRow8s2 (atG censusClass8 175) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_176 : censusRow8s2 (atG censusClass8 176) = censusRows8s2DLit.getD 43 [] := by decide

theorem censusRowGetD_177 : censusRow8s2 (atG censusClass8 177) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_178 : censusRow8s2 (atG censusClass8 178) = censusRows8s2DLit.getD 31 [] := by decide

theorem censusRowGetD_179 : censusRow8s2 (atG censusClass8 179) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_180 : censusRow8s2 (atG censusClass8 180) = censusRows8s2DLit.getD 110 [] := by decide

theorem censusRowGetD_181 : censusRow8s2 (atG censusClass8 181) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_182 : censusRow8s2 (atG censusClass8 182) = censusRows8s2DLit.getD 6 [] := by decide

theorem censusRowGetD_183 : censusRow8s2 (atG censusClass8 183) = censusRows8s2DLit.getD 9 [] := by decide

theorem censusRowGetD_184 : censusRow8s2 (atG censusClass8 184) = censusRows8s2DLit.getD 15 [] := by decide

theorem censusRowGetD_185 : censusRow8s2 (atG censusClass8 185) = censusRows8s2DLit.getD 110 [] := by decide

theorem censusRowGetD_186 : censusRow8s2 (atG censusClass8 186) = censusRows8s2DLit.getD 36 [] := by decide

theorem censusRowGetD_187 : censusRow8s2 (atG censusClass8 187) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_188 : censusRow8s2 (atG censusClass8 188) = censusRows8s2DLit.getD 59 [] := by decide

theorem censusRowGetD_189 : censusRow8s2 (atG censusClass8 189) = censusRows8s2DLit.getD 71 [] := by decide

theorem censusRowGetD_190 : censusRow8s2 (atG censusClass8 190) = censusRows8s2DLit.getD 92 [] := by decide

theorem censusRowGetD_191 : censusRow8s2 (atG censusClass8 191) = censusRows8s2DLit.getD 101 [] := by decide

theorem censusRowGetD_192 : censusRow8s2 (atG censusClass8 192) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_193 : censusRow8s2 (atG censusClass8 193) = censusRows8s2DLit.getD 53 [] := by decide

theorem censusRowGetD_194 : censusRow8s2 (atG censusClass8 194) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_195 : censusRow8s2 (atG censusClass8 195) = censusRows8s2DLit.getD 42 [] := by decide

theorem censusRowGetD_196 : censusRow8s2 (atG censusClass8 196) = censusRows8s2DLit.getD 111 [] := by decide

theorem censusRowGetD_197 : censusRow8s2 (atG censusClass8 197) = censusRows8s2DLit.getD 112 [] := by decide

theorem censusRowGetD_198 : censusRow8s2 (atG censusClass8 198) = censusRows8s2DLit.getD 113 [] := by decide

theorem censusRowGetD_199 : censusRow8s2 (atG censusClass8 199) = censusRows8s2DLit.getD 114 [] := by decide

theorem censusRowGetD_200 : censusRow8s2 (atG censusClass8 200) = censusRows8s2DLit.getD 115 [] := by decide

theorem censusRowGetD_201 : censusRow8s2 (atG censusClass8 201) = censusRows8s2DLit.getD 116 [] := by decide

theorem censusRowGetD_202 : censusRow8s2 (atG censusClass8 202) = censusRows8s2DLit.getD 46 [] := by decide

theorem censusRowGetD_203 : censusRow8s2 (atG censusClass8 203) = censusRows8s2DLit.getD 117 [] := by decide

theorem censusRowGetD_204 : censusRow8s2 (atG censusClass8 204) = censusRows8s2DLit.getD 118 [] := by decide

theorem censusRowGetD_205 : censusRow8s2 (atG censusClass8 205) = censusRows8s2DLit.getD 119 [] := by decide

theorem censusRowGetD_206 : censusRow8s2 (atG censusClass8 206) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_207 : censusRow8s2 (atG censusClass8 207) = censusRows8s2DLit.getD 59 [] := by decide

theorem censusRowGetD_208 : censusRow8s2 (atG censusClass8 208) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_209 : censusRow8s2 (atG censusClass8 209) = censusRows8s2DLit.getD 92 [] := by decide

theorem censusRowGetD_210 : censusRow8s2 (atG censusClass8 210) = censusRows8s2DLit.getD 100 [] := by decide

theorem censusRowGetD_211 : censusRow8s2 (atG censusClass8 211) = censusRows8s2DLit.getD 87 [] := by decide

theorem censusRowGetD_212 : censusRow8s2 (atG censusClass8 212) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_213 : censusRow8s2 (atG censusClass8 213) = censusRows8s2DLit.getD 41 [] := by decide

theorem censusRowGetD_214 : censusRow8s2 (atG censusClass8 214) = censusRows8s2DLit.getD 120 [] := by decide

theorem censusRowGetD_215 : censusRow8s2 (atG censusClass8 215) = censusRows8s2DLit.getD 121 [] := by decide

theorem censusRowGetD_216 : censusRow8s2 (atG censusClass8 216) = censusRows8s2DLit.getD 122 [] := by decide

theorem censusRowGetD_217 : censusRow8s2 (atG censusClass8 217) = censusRows8s2DLit.getD 123 [] := by decide

theorem censusRowGetD_218 : censusRow8s2 (atG censusClass8 218) = censusRows8s2DLit.getD 120 [] := by decide

theorem censusRowGetD_219 : censusRow8s2 (atG censusClass8 219) = censusRows8s2DLit.getD 124 [] := by decide

theorem censusRowGetD_220 : censusRow8s2 (atG censusClass8 220) = censusRows8s2DLit.getD 47 [] := by decide

theorem censusRowGetD_221 : censusRow8s2 (atG censusClass8 221) = censusRows8s2DLit.getD 125 [] := by decide

theorem censusRowGetD_222 : censusRow8s2 (atG censusClass8 222) = censusRows8s2DLit.getD 126 [] := by decide

theorem censusRowGetD_223 : censusRow8s2 (atG censusClass8 223) = censusRows8s2DLit.getD 127 [] := by decide

theorem censusRowGetD_224 : censusRow8s2 (atG censusClass8 224) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_225 : censusRow8s2 (atG censusClass8 225) = censusRows8s2DLit.getD 71 [] := by decide

theorem censusRowGetD_226 : censusRow8s2 (atG censusClass8 226) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_227 : censusRow8s2 (atG censusClass8 227) = censusRows8s2DLit.getD 96 [] := by decide

theorem censusRowGetD_228 : censusRow8s2 (atG censusClass8 228) = censusRows8s2DLit.getD 128 [] := by decide

theorem censusRowGetD_229 : censusRow8s2 (atG censusClass8 229) = censusRows8s2DLit.getD 86 [] := by decide

theorem censusRowGetD_230 : censusRow8s2 (atG censusClass8 230) = censusRows8s2DLit.getD 79 [] := by decide

theorem censusRowGetD_231 : censusRow8s2 (atG censusClass8 231) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_232 : censusRow8s2 (atG censusClass8 232) = censusRows8s2DLit.getD 28 [] := by decide

theorem censusRowGetD_233 : censusRow8s2 (atG censusClass8 233) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_234 : censusRow8s2 (atG censusClass8 234) = censusRows8s2DLit.getD 129 [] := by decide

theorem censusRowGetD_235 : censusRow8s2 (atG censusClass8 235) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_236 : censusRow8s2 (atG censusClass8 236) = censusRows8s2DLit.getD 3 [] := by decide

theorem censusRowGetD_237 : censusRow8s2 (atG censusClass8 237) = censusRows8s2DLit.getD 12 [] := by decide

theorem censusRowGetD_238 : censusRow8s2 (atG censusClass8 238) = censusRows8s2DLit.getD 15 [] := by decide

theorem censusRowGetD_239 : censusRow8s2 (atG censusClass8 239) = censusRows8s2DLit.getD 129 [] := by decide

theorem censusRowGetD_240 : censusRow8s2 (atG censusClass8 240) = censusRows8s2DLit.getD 36 [] := by decide

theorem censusRowGetD_241 : censusRow8s2 (atG censusClass8 241) = censusRows8s2DLit.getD 59 [] := by decide

theorem censusRowGetD_242 : censusRow8s2 (atG censusClass8 242) = censusRows8s2DLit.getD 71 [] := by decide

theorem censusRowGetD_243 : censusRow8s2 (atG censusClass8 243) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_244 : censusRow8s2 (atG censusClass8 244) = censusRows8s2DLit.getD 92 [] := by decide

theorem censusRowGetD_245 : censusRow8s2 (atG censusClass8 245) = censusRows8s2DLit.getD 98 [] := by decide

theorem censusRowGetD_246 : censusRow8s2 (atG censusClass8 246) = censusRows8s2DLit.getD 85 [] := by decide

theorem censusRowGetD_247 : censusRow8s2 (atG censusClass8 247) = censusRows8s2DLit.getD 78 [] := by decide

theorem censusRowGetD_248 : censusRow8s2 (atG censusClass8 248) = censusRows8s2DLit.getD 65 [] := by decide

theorem censusRowGetD_249 : censusRow8s2 (atG censusClass8 249) = censusRows8s2DLit.getD 130 [] := by decide

theorem censusRowGetD_250 : censusRow8s2 (atG censusClass8 250) = censusRows8s2DLit.getD 131 [] := by decide

theorem censusRowGetD_251 : censusRow8s2 (atG censusClass8 251) = censusRows8s2DLit.getD 132 [] := by decide

theorem censusRowGetD_252 : censusRow8s2 (atG censusClass8 252) = censusRows8s2DLit.getD 133 [] := by decide

theorem censusRowGetD_253 : censusRow8s2 (atG censusClass8 253) = censusRows8s2DLit.getD 48 [] := by decide

theorem censusRowGetD_254 : censusRow8s2 (atG censusClass8 254) = censusRows8s2DLit.getD 134 [] := by decide

theorem censusRowGetD_255 : censusRow8s2 (atG censusClass8 255) = censusRows8s2DLit.getD 135 [] := by decide

theorem censusRowGetD_256 : censusRow8s2 (atG censusClass8 256) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_257 : censusRow8s2 (atG censusClass8 257) = censusRows8s2DLit.getD 136 [] := by decide

theorem censusRowGetD_258 : censusRow8s2 (atG censusClass8 258) = censusRows8s2DLit.getD 137 [] := by decide

theorem censusRowGetD_259 : censusRow8s2 (atG censusClass8 259) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_260 : censusRow8s2 (atG censusClass8 260) = censusRows8s2DLit.getD 96 [] := by decide

theorem censusRowGetD_261 : censusRow8s2 (atG censusClass8 261) = censusRows8s2DLit.getD 138 [] := by decide

theorem censusRowGetD_262 : censusRow8s2 (atG censusClass8 262) = censusRows8s2DLit.getD 84 [] := by decide

theorem censusRowGetD_263 : censusRow8s2 (atG censusClass8 263) = censusRows8s2DLit.getD 139 [] := by decide

theorem censusRowGetD_264 : censusRow8s2 (atG censusClass8 264) = censusRows8s2DLit.getD 140 [] := by decide

theorem censusRowGetD_265 : censusRow8s2 (atG censusClass8 265) = censusRows8s2DLit.getD 52 [] := by decide

theorem censusRowGetD_266 : censusRow8s2 (atG censusClass8 266) = censusRows8s2DLit.getD 0 [] := by decide

theorem censusRowGetD_267 : censusRow8s2 (atG censusClass8 267) = censusRows8s2DLit.getD 1 [] := by decide

theorem censusRowGetD_268 : censusRow8s2 (atG censusClass8 268) = censusRows8s2DLit.getD 14 [] := by decide

theorem censusRowGetD_269 : censusRow8s2 (atG censusClass8 269) = censusRows8s2DLit.getD 15 [] := by decide

theorem censusRowGetD_270 : censusRow8s2 (atG censusClass8 270) = censusRows8s2DLit.getD 141 [] := by decide

theorem censusRowGetD_271 : censusRow8s2 (atG censusClass8 271) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_272 : censusRow8s2 (atG censusClass8 272) = censusRows8s2DLit.getD 142 [] := by decide

theorem censusRowGetD_273 : censusRow8s2 (atG censusClass8 273) = censusRows8s2DLit.getD 143 [] := by decide

theorem censusRowGetD_274 : censusRow8s2 (atG censusClass8 274) = censusRows8s2DLit.getD 27 [] := by decide

theorem censusRowGetD_275 : censusRow8s2 (atG censusClass8 275) = censusRows8s2DLit.getD 94 [] := by decide

theorem censusRowGetD_276 : censusRow8s2 (atG censusClass8 276) = censusRows8s2DLit.getD 144 [] := by decide

theorem censusRowGetD_277 : censusRow8s2 (atG censusClass8 277) = censusRows8s2DLit.getD 14 [] := by decide

theorem censusRowGetD_278 : censusRow8s2 (atG censusClass8 278) = censusRows8s2DLit.getD 145 [] := by decide

theorem censusRowGetD_279 : censusRow8s2 (atG censusClass8 279) = censusRows8s2DLit.getD 146 [] := by decide

theorem censusRowGetD_280 : censusRow8s2 (atG censusClass8 280) = censusRows8s2DLit.getD 14 [] := by decide

theorem censusRowGetD_281 : censusRow8s2 (atG censusClass8 281) = censusRows8s2DLit.getD 147 [] := by decide

theorem censusRowGetD_282 : censusRow8s2 (atG censusClass8 282) = censusRows8s2DLit.getD 25 [] := by decide

theorem censusRowGetD_283 : censusRow8s2 (atG censusClass8 283) = censusRows8s2DLit.getD 17 [] := by decide

theorem censusRowGetD_284 : censusRow8s2 (atG censusClass8 284) = censusRows8s2DLit.getD 148 [] := by decide

theorem censusRowGetD_285 : censusRow8s2 (atG censusClass8 285) = censusRows8s2DLit.getD 50 [] := by decide

theorem censusRowGetD_286 : censusRow8s2 (atG censusClass8 286) = censusRows8s2DLit.getD 136 [] := by decide

theorem censusRowGetD_287 : censusRow8s2 (atG censusClass8 287) = censusRows8s2DLit.getD 149 [] := by decide

theorem censusRowGetD_288 : censusRow8s2 (atG censusClass8 288) = censusRows8s2DLit.getD 82 [] := by decide

theorem censusRowGetD_289 : censusRow8s2 (atG censusClass8 289) = censusRows8s2DLit.getD 96 [] := by decide

theorem censusRowGetD_290 : censusRow8s2 (atG censusClass8 290) = censusRows8s2DLit.getD 150 [] := by decide

theorem censusRowGetD_291 : censusRow8s2 (atG censusClass8 291) = censusRows8s2DLit.getD 83 [] := by decide

theorem censusRowGetD_292 : censusRow8s2 (atG censusClass8 292) = censusRows8s2DLit.getD 151 [] := by decide

theorem censusRowGetD_293 : censusRow8s2 (atG censusClass8 293) = censusRows8s2DLit.getD 152 [] := by decide

theorem censusRowGetD_294 : censusRow8s2 (atG censusClass8 294) = censusRows8s2DLit.getD 51 [] := by decide

theorem censusRowGetD_295 : censusRow8s2 (atG censusClass8 295) = censusRows8s2DLit.getD 153 [] := by decide

theorem censusRowGetD_296 : censusRow8s2 (atG censusClass8 296) = censusRows8s2DLit.getD 26 [] := by decide

theorem censusRowGetD_297 : censusRow8s2 (atG censusClass8 297) = censusRows8s2DLit.getD 27 [] := by decide

/-- The dispatched applicate: any census gate's row is the banked
distinct-census-rows' entry at its distinct index. -/
theorem censusRow_getD_lit (i : Nat) (hi : i < censusClass8.length) :
    censusRow8s2 (atG censusClass8 i) = censusRows8s2DLit.getD (censusDidxOf i) [] := by
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
  · exact censusRowGetD_0
  · exact censusRowGetD_1
  · exact censusRowGetD_2
  · exact censusRowGetD_3
  · exact censusRowGetD_4
  · exact censusRowGetD_5
  · exact censusRowGetD_6
  · exact censusRowGetD_7
  · exact censusRowGetD_8
  · exact censusRowGetD_9
  · exact censusRowGetD_10
  · exact censusRowGetD_11
  · exact censusRowGetD_12
  · exact censusRowGetD_13
  · exact censusRowGetD_14
  · exact censusRowGetD_15
  · exact censusRowGetD_16
  · exact censusRowGetD_17
  · exact censusRowGetD_18
  · exact censusRowGetD_19
  · exact censusRowGetD_20
  · exact censusRowGetD_21
  · exact censusRowGetD_22
  · exact censusRowGetD_23
  · exact censusRowGetD_24
  · exact censusRowGetD_25
  · exact censusRowGetD_26
  · exact censusRowGetD_27
  · exact censusRowGetD_28
  · exact censusRowGetD_29
  · exact censusRowGetD_30
  · exact censusRowGetD_31
  · exact censusRowGetD_32
  · exact censusRowGetD_33
  · exact censusRowGetD_34
  · exact censusRowGetD_35
  · exact censusRowGetD_36
  · exact censusRowGetD_37
  · exact censusRowGetD_38
  · exact censusRowGetD_39
  · exact censusRowGetD_40
  · exact censusRowGetD_41
  · exact censusRowGetD_42
  · exact censusRowGetD_43
  · exact censusRowGetD_44
  · exact censusRowGetD_45
  · exact censusRowGetD_46
  · exact censusRowGetD_47
  · exact censusRowGetD_48
  · exact censusRowGetD_49
  · exact censusRowGetD_50
  · exact censusRowGetD_51
  · exact censusRowGetD_52
  · exact censusRowGetD_53
  · exact censusRowGetD_54
  · exact censusRowGetD_55
  · exact censusRowGetD_56
  · exact censusRowGetD_57
  · exact censusRowGetD_58
  · exact censusRowGetD_59
  · exact censusRowGetD_60
  · exact censusRowGetD_61
  · exact censusRowGetD_62
  · exact censusRowGetD_63
  · exact censusRowGetD_64
  · exact censusRowGetD_65
  · exact censusRowGetD_66
  · exact censusRowGetD_67
  · exact censusRowGetD_68
  · exact censusRowGetD_69
  · exact censusRowGetD_70
  · exact censusRowGetD_71
  · exact censusRowGetD_72
  · exact censusRowGetD_73
  · exact censusRowGetD_74
  · exact censusRowGetD_75
  · exact censusRowGetD_76
  · exact censusRowGetD_77
  · exact censusRowGetD_78
  · exact censusRowGetD_79
  · exact censusRowGetD_80
  · exact censusRowGetD_81
  · exact censusRowGetD_82
  · exact censusRowGetD_83
  · exact censusRowGetD_84
  · exact censusRowGetD_85
  · exact censusRowGetD_86
  · exact censusRowGetD_87
  · exact censusRowGetD_88
  · exact censusRowGetD_89
  · exact censusRowGetD_90
  · exact censusRowGetD_91
  · exact censusRowGetD_92
  · exact censusRowGetD_93
  · exact censusRowGetD_94
  · exact censusRowGetD_95
  · exact censusRowGetD_96
  · exact censusRowGetD_97
  · exact censusRowGetD_98
  · exact censusRowGetD_99
  · exact censusRowGetD_100
  · exact censusRowGetD_101
  · exact censusRowGetD_102
  · exact censusRowGetD_103
  · exact censusRowGetD_104
  · exact censusRowGetD_105
  · exact censusRowGetD_106
  · exact censusRowGetD_107
  · exact censusRowGetD_108
  · exact censusRowGetD_109
  · exact censusRowGetD_110
  · exact censusRowGetD_111
  · exact censusRowGetD_112
  · exact censusRowGetD_113
  · exact censusRowGetD_114
  · exact censusRowGetD_115
  · exact censusRowGetD_116
  · exact censusRowGetD_117
  · exact censusRowGetD_118
  · exact censusRowGetD_119
  · exact censusRowGetD_120
  · exact censusRowGetD_121
  · exact censusRowGetD_122
  · exact censusRowGetD_123
  · exact censusRowGetD_124
  · exact censusRowGetD_125
  · exact censusRowGetD_126
  · exact censusRowGetD_127
  · exact censusRowGetD_128
  · exact censusRowGetD_129
  · exact censusRowGetD_130
  · exact censusRowGetD_131
  · exact censusRowGetD_132
  · exact censusRowGetD_133
  · exact censusRowGetD_134
  · exact censusRowGetD_135
  · exact censusRowGetD_136
  · exact censusRowGetD_137
  · exact censusRowGetD_138
  · exact censusRowGetD_139
  · exact censusRowGetD_140
  · exact censusRowGetD_141
  · exact censusRowGetD_142
  · exact censusRowGetD_143
  · exact censusRowGetD_144
  · exact censusRowGetD_145
  · exact censusRowGetD_146
  · exact censusRowGetD_147
  · exact censusRowGetD_148
  · exact censusRowGetD_149
  · exact censusRowGetD_150
  · exact censusRowGetD_151
  · exact censusRowGetD_152
  · exact censusRowGetD_153
  · exact censusRowGetD_154
  · exact censusRowGetD_155
  · exact censusRowGetD_156
  · exact censusRowGetD_157
  · exact censusRowGetD_158
  · exact censusRowGetD_159
  · exact censusRowGetD_160
  · exact censusRowGetD_161
  · exact censusRowGetD_162
  · exact censusRowGetD_163
  · exact censusRowGetD_164
  · exact censusRowGetD_165
  · exact censusRowGetD_166
  · exact censusRowGetD_167
  · exact censusRowGetD_168
  · exact censusRowGetD_169
  · exact censusRowGetD_170
  · exact censusRowGetD_171
  · exact censusRowGetD_172
  · exact censusRowGetD_173
  · exact censusRowGetD_174
  · exact censusRowGetD_175
  · exact censusRowGetD_176
  · exact censusRowGetD_177
  · exact censusRowGetD_178
  · exact censusRowGetD_179
  · exact censusRowGetD_180
  · exact censusRowGetD_181
  · exact censusRowGetD_182
  · exact censusRowGetD_183
  · exact censusRowGetD_184
  · exact censusRowGetD_185
  · exact censusRowGetD_186
  · exact censusRowGetD_187
  · exact censusRowGetD_188
  · exact censusRowGetD_189
  · exact censusRowGetD_190
  · exact censusRowGetD_191
  · exact censusRowGetD_192
  · exact censusRowGetD_193
  · exact censusRowGetD_194
  · exact censusRowGetD_195
  · exact censusRowGetD_196
  · exact censusRowGetD_197
  · exact censusRowGetD_198
  · exact censusRowGetD_199
  · exact censusRowGetD_200
  · exact censusRowGetD_201
  · exact censusRowGetD_202
  · exact censusRowGetD_203
  · exact censusRowGetD_204
  · exact censusRowGetD_205
  · exact censusRowGetD_206
  · exact censusRowGetD_207
  · exact censusRowGetD_208
  · exact censusRowGetD_209
  · exact censusRowGetD_210
  · exact censusRowGetD_211
  · exact censusRowGetD_212
  · exact censusRowGetD_213
  · exact censusRowGetD_214
  · exact censusRowGetD_215
  · exact censusRowGetD_216
  · exact censusRowGetD_217
  · exact censusRowGetD_218
  · exact censusRowGetD_219
  · exact censusRowGetD_220
  · exact censusRowGetD_221
  · exact censusRowGetD_222
  · exact censusRowGetD_223
  · exact censusRowGetD_224
  · exact censusRowGetD_225
  · exact censusRowGetD_226
  · exact censusRowGetD_227
  · exact censusRowGetD_228
  · exact censusRowGetD_229
  · exact censusRowGetD_230
  · exact censusRowGetD_231
  · exact censusRowGetD_232
  · exact censusRowGetD_233
  · exact censusRowGetD_234
  · exact censusRowGetD_235
  · exact censusRowGetD_236
  · exact censusRowGetD_237
  · exact censusRowGetD_238
  · exact censusRowGetD_239
  · exact censusRowGetD_240
  · exact censusRowGetD_241
  · exact censusRowGetD_242
  · exact censusRowGetD_243
  · exact censusRowGetD_244
  · exact censusRowGetD_245
  · exact censusRowGetD_246
  · exact censusRowGetD_247
  · exact censusRowGetD_248
  · exact censusRowGetD_249
  · exact censusRowGetD_250
  · exact censusRowGetD_251
  · exact censusRowGetD_252
  · exact censusRowGetD_253
  · exact censusRowGetD_254
  · exact censusRowGetD_255
  · exact censusRowGetD_256
  · exact censusRowGetD_257
  · exact censusRowGetD_258
  · exact censusRowGetD_259
  · exact censusRowGetD_260
  · exact censusRowGetD_261
  · exact censusRowGetD_262
  · exact censusRowGetD_263
  · exact censusRowGetD_264
  · exact censusRowGetD_265
  · exact censusRowGetD_266
  · exact censusRowGetD_267
  · exact censusRowGetD_268
  · exact censusRowGetD_269
  · exact censusRowGetD_270
  · exact censusRowGetD_271
  · exact censusRowGetD_272
  · exact censusRowGetD_273
  · exact censusRowGetD_274
  · exact censusRowGetD_275
  · exact censusRowGetD_276
  · exact censusRowGetD_277
  · exact censusRowGetD_278
  · exact censusRowGetD_279
  · exact censusRowGetD_280
  · exact censusRowGetD_281
  · exact censusRowGetD_282
  · exact censusRowGetD_283
  · exact censusRowGetD_284
  · exact censusRowGetD_285
  · exact censusRowGetD_286
  · exact censusRowGetD_287
  · exact censusRowGetD_288
  · exact censusRowGetD_289
  · exact censusRowGetD_290
  · exact censusRowGetD_291
  · exact censusRowGetD_292
  · exact censusRowGetD_293
  · exact censusRowGetD_294
  · exact censusRowGetD_295
  · exact censusRowGetD_296
  · exact censusRowGetD_297

end B5Q
