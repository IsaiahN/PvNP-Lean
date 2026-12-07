import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep
import LeanReceipts.B5QFlat0
import LeanReceipts.B5QFlat1
import LeanReceipts.B5QFlat2
import LeanReceipts.B5QFlat3
import LeanReceipts.B5QFlat4
import LeanReceipts.B5QFlat5
import LeanReceipts.B5QFlat6
import LeanReceipts.B5QFlat7

/- B5QFlatOuter: the flat-product scan's dispatch (the Prep's
scanInner_of_mem pattern verbatim, re-pointed to the flat tables): a
census member's head row's scan follows from its index's per-head
decide. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The scan's per-head form at a census member (the flat-product
route's dispatch - the 298-way index dispatch). -/
theorem scanFlat_of_mem (g : MidRich) (hg : g ∈ censusClass8) :
    orPairs8s2.all (scanPred8s2p (censusRow8s2 g)) = true := by
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  rw [← hgi]
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
  · exact scanFlat_per_0
  · exact scanFlat_per_1
  · exact scanFlat_per_2
  · exact scanFlat_per_3
  · exact scanFlat_per_4
  · exact scanFlat_per_5
  · exact scanFlat_per_6
  · exact scanFlat_per_7
  · exact scanFlat_per_8
  · exact scanFlat_per_9
  · exact scanFlat_per_10
  · exact scanFlat_per_11
  · exact scanFlat_per_12
  · exact scanFlat_per_13
  · exact scanFlat_per_14
  · exact scanFlat_per_15
  · exact scanFlat_per_16
  · exact scanFlat_per_17
  · exact scanFlat_per_18
  · exact scanFlat_per_19
  · exact scanFlat_per_20
  · exact scanFlat_per_21
  · exact scanFlat_per_22
  · exact scanFlat_per_23
  · exact scanFlat_per_24
  · exact scanFlat_per_25
  · exact scanFlat_per_26
  · exact scanFlat_per_27
  · exact scanFlat_per_28
  · exact scanFlat_per_29
  · exact scanFlat_per_30
  · exact scanFlat_per_31
  · exact scanFlat_per_32
  · exact scanFlat_per_33
  · exact scanFlat_per_34
  · exact scanFlat_per_35
  · exact scanFlat_per_36
  · exact scanFlat_per_37
  · exact scanFlat_per_38
  · exact scanFlat_per_39
  · exact scanFlat_per_40
  · exact scanFlat_per_41
  · exact scanFlat_per_42
  · exact scanFlat_per_43
  · exact scanFlat_per_44
  · exact scanFlat_per_45
  · exact scanFlat_per_46
  · exact scanFlat_per_47
  · exact scanFlat_per_48
  · exact scanFlat_per_49
  · exact scanFlat_per_50
  · exact scanFlat_per_51
  · exact scanFlat_per_52
  · exact scanFlat_per_53
  · exact scanFlat_per_54
  · exact scanFlat_per_55
  · exact scanFlat_per_56
  · exact scanFlat_per_57
  · exact scanFlat_per_58
  · exact scanFlat_per_59
  · exact scanFlat_per_60
  · exact scanFlat_per_61
  · exact scanFlat_per_62
  · exact scanFlat_per_63
  · exact scanFlat_per_64
  · exact scanFlat_per_65
  · exact scanFlat_per_66
  · exact scanFlat_per_67
  · exact scanFlat_per_68
  · exact scanFlat_per_69
  · exact scanFlat_per_70
  · exact scanFlat_per_71
  · exact scanFlat_per_72
  · exact scanFlat_per_73
  · exact scanFlat_per_74
  · exact scanFlat_per_75
  · exact scanFlat_per_76
  · exact scanFlat_per_77
  · exact scanFlat_per_78
  · exact scanFlat_per_79
  · exact scanFlat_per_80
  · exact scanFlat_per_81
  · exact scanFlat_per_82
  · exact scanFlat_per_83
  · exact scanFlat_per_84
  · exact scanFlat_per_85
  · exact scanFlat_per_86
  · exact scanFlat_per_87
  · exact scanFlat_per_88
  · exact scanFlat_per_89
  · exact scanFlat_per_90
  · exact scanFlat_per_91
  · exact scanFlat_per_92
  · exact scanFlat_per_93
  · exact scanFlat_per_94
  · exact scanFlat_per_95
  · exact scanFlat_per_96
  · exact scanFlat_per_97
  · exact scanFlat_per_98
  · exact scanFlat_per_99
  · exact scanFlat_per_100
  · exact scanFlat_per_101
  · exact scanFlat_per_102
  · exact scanFlat_per_103
  · exact scanFlat_per_104
  · exact scanFlat_per_105
  · exact scanFlat_per_106
  · exact scanFlat_per_107
  · exact scanFlat_per_108
  · exact scanFlat_per_109
  · exact scanFlat_per_110
  · exact scanFlat_per_111
  · exact scanFlat_per_112
  · exact scanFlat_per_113
  · exact scanFlat_per_114
  · exact scanFlat_per_115
  · exact scanFlat_per_116
  · exact scanFlat_per_117
  · exact scanFlat_per_118
  · exact scanFlat_per_119
  · exact scanFlat_per_120
  · exact scanFlat_per_121
  · exact scanFlat_per_122
  · exact scanFlat_per_123
  · exact scanFlat_per_124
  · exact scanFlat_per_125
  · exact scanFlat_per_126
  · exact scanFlat_per_127
  · exact scanFlat_per_128
  · exact scanFlat_per_129
  · exact scanFlat_per_130
  · exact scanFlat_per_131
  · exact scanFlat_per_132
  · exact scanFlat_per_133
  · exact scanFlat_per_134
  · exact scanFlat_per_135
  · exact scanFlat_per_136
  · exact scanFlat_per_137
  · exact scanFlat_per_138
  · exact scanFlat_per_139
  · exact scanFlat_per_140
  · exact scanFlat_per_141
  · exact scanFlat_per_142
  · exact scanFlat_per_143
  · exact scanFlat_per_144
  · exact scanFlat_per_145
  · exact scanFlat_per_146
  · exact scanFlat_per_147
  · exact scanFlat_per_148
  · exact scanFlat_per_149
  · exact scanFlat_per_150
  · exact scanFlat_per_151
  · exact scanFlat_per_152
  · exact scanFlat_per_153
  · exact scanFlat_per_154
  · exact scanFlat_per_155
  · exact scanFlat_per_156
  · exact scanFlat_per_157
  · exact scanFlat_per_158
  · exact scanFlat_per_159
  · exact scanFlat_per_160
  · exact scanFlat_per_161
  · exact scanFlat_per_162
  · exact scanFlat_per_163
  · exact scanFlat_per_164
  · exact scanFlat_per_165
  · exact scanFlat_per_166
  · exact scanFlat_per_167
  · exact scanFlat_per_168
  · exact scanFlat_per_169
  · exact scanFlat_per_170
  · exact scanFlat_per_171
  · exact scanFlat_per_172
  · exact scanFlat_per_173
  · exact scanFlat_per_174
  · exact scanFlat_per_175
  · exact scanFlat_per_176
  · exact scanFlat_per_177
  · exact scanFlat_per_178
  · exact scanFlat_per_179
  · exact scanFlat_per_180
  · exact scanFlat_per_181
  · exact scanFlat_per_182
  · exact scanFlat_per_183
  · exact scanFlat_per_184
  · exact scanFlat_per_185
  · exact scanFlat_per_186
  · exact scanFlat_per_187
  · exact scanFlat_per_188
  · exact scanFlat_per_189
  · exact scanFlat_per_190
  · exact scanFlat_per_191
  · exact scanFlat_per_192
  · exact scanFlat_per_193
  · exact scanFlat_per_194
  · exact scanFlat_per_195
  · exact scanFlat_per_196
  · exact scanFlat_per_197
  · exact scanFlat_per_198
  · exact scanFlat_per_199
  · exact scanFlat_per_200
  · exact scanFlat_per_201
  · exact scanFlat_per_202
  · exact scanFlat_per_203
  · exact scanFlat_per_204
  · exact scanFlat_per_205
  · exact scanFlat_per_206
  · exact scanFlat_per_207
  · exact scanFlat_per_208
  · exact scanFlat_per_209
  · exact scanFlat_per_210
  · exact scanFlat_per_211
  · exact scanFlat_per_212
  · exact scanFlat_per_213
  · exact scanFlat_per_214
  · exact scanFlat_per_215
  · exact scanFlat_per_216
  · exact scanFlat_per_217
  · exact scanFlat_per_218
  · exact scanFlat_per_219
  · exact scanFlat_per_220
  · exact scanFlat_per_221
  · exact scanFlat_per_222
  · exact scanFlat_per_223
  · exact scanFlat_per_224
  · exact scanFlat_per_225
  · exact scanFlat_per_226
  · exact scanFlat_per_227
  · exact scanFlat_per_228
  · exact scanFlat_per_229
  · exact scanFlat_per_230
  · exact scanFlat_per_231
  · exact scanFlat_per_232
  · exact scanFlat_per_233
  · exact scanFlat_per_234
  · exact scanFlat_per_235
  · exact scanFlat_per_236
  · exact scanFlat_per_237
  · exact scanFlat_per_238
  · exact scanFlat_per_239
  · exact scanFlat_per_240
  · exact scanFlat_per_241
  · exact scanFlat_per_242
  · exact scanFlat_per_243
  · exact scanFlat_per_244
  · exact scanFlat_per_245
  · exact scanFlat_per_246
  · exact scanFlat_per_247
  · exact scanFlat_per_248
  · exact scanFlat_per_249
  · exact scanFlat_per_250
  · exact scanFlat_per_251
  · exact scanFlat_per_252
  · exact scanFlat_per_253
  · exact scanFlat_per_254
  · exact scanFlat_per_255
  · exact scanFlat_per_256
  · exact scanFlat_per_257
  · exact scanFlat_per_258
  · exact scanFlat_per_259
  · exact scanFlat_per_260
  · exact scanFlat_per_261
  · exact scanFlat_per_262
  · exact scanFlat_per_263
  · exact scanFlat_per_264
  · exact scanFlat_per_265
  · exact scanFlat_per_266
  · exact scanFlat_per_267
  · exact scanFlat_per_268
  · exact scanFlat_per_269
  · exact scanFlat_per_270
  · exact scanFlat_per_271
  · exact scanFlat_per_272
  · exact scanFlat_per_273
  · exact scanFlat_per_274
  · exact scanFlat_per_275
  · exact scanFlat_per_276
  · exact scanFlat_per_277
  · exact scanFlat_per_278
  · exact scanFlat_per_279
  · exact scanFlat_per_280
  · exact scanFlat_per_281
  · exact scanFlat_per_282
  · exact scanFlat_per_283
  · exact scanFlat_per_284
  · exact scanFlat_per_285
  · exact scanFlat_per_286
  · exact scanFlat_per_287
  · exact scanFlat_per_288
  · exact scanFlat_per_289
  · exact scanFlat_per_290
  · exact scanFlat_per_291
  · exact scanFlat_per_292
  · exact scanFlat_per_293
  · exact scanFlat_per_294
  · exact scanFlat_per_295
  · exact scanFlat_per_296
  · exact scanFlat_per_297

end B5Q
