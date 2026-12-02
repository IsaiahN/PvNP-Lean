from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

old_fk = """{id:'fk',label:'Feige–Kilian anti-checker',short:'Feige–Kilian',status:'named',x:120,y:110,
 effect:'If this paid, you would hold a multiset of inputs that every size-s circuit fails on a fraction of — existence, not construction.',
 source:'Feige and Kilian, STOC 2000 / SICOMP 2002, "Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory"',
 statement:'An anti-checker for L against size s exists; proved by min–max.',
 excludes:'Nothing — it supplies an existence witness only',
 open:'Constructivity; worst-case hypothesis; feasibility in EF',
 bonds:'is_instance_of the antichecker concept; subsumes the constructive variants',
 fig:FIG.f9,reverse:'A paper showing the min–max antichecker is constructive'}"""
new_fk = """{id:'fk',label:'Lipton–Young anti-checker (CORRECTED)',short:'Lipton–Young',status:'named',x:120,y:110,
 effect:'If this paid, you would hold a multiset of inputs that every size-s circuit fails on a fraction of — existence, not construction.',
 source:'Lipton and Young, STOC 1994 / SICOMP 2002, "Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory"; corrected from Feige–Kilian, whose actual paper is refereed games',
 statement:'An anti-checker for L against size s exists by min–max when s <= CL(n)/27n; size O(s) with error fraction about one-sixth. Conditional on the hardness-at-size premise, not ZFC-unconditional.',
 excludes:'Nothing — it supplies an existence witness only',
 open:'Constructivity; worst-case hypothesis; feasibility in EF',
 bonds:'is_instance_of the antichecker concept; subsumes the constructive variants',
 fig:FIG.f9,reverse:'A paper showing the min–max antichecker is constructive'}"""
print('fk', old_fk in s)
s = s.replace(old_fk, new_fk, 1)

old_ly = """{id:'ly',label:'Set A exists — Lipton–Young',short:'Lipton–Young',status:'named',x:790,y:240,
 effect:'If this paid, the poly-size adversary set A would be known to exist without assumptions.',
 source:'Lipton–Young, as reported in Efficient Adversaries (CCC 2026)',
 statement:'The set-existence half of Condition 2 is unconditional.',
 excludes:'The unknown "find A" — that half is closed',
 open:'The EF proof of the transformation',
 bonds:'subsumes the set-existence part of Condition 2',
 fig:FIG.f13,reverse:'A paper showing the known set fails the required EF property'}"""
new_ly = """{id:'ly',label:'Set A exists — Lipton–Young (conditional)',short:'Lipton–Young',status:'named',x:790,y:240,
 effect:'If this paid, the poly-size adversary set A would be known to exist under the hardness premise.',
 source:'Lipton–Young STOC 1994 / SICOMP 2002, verified original; Efficient Adversaries CCC 2026 Theorem 1',
 statement:'The set-existence half of Condition 2 holds relative to the hardness-at-size premise; CCC 2026 shorthand says unconditional, but the original theorem is conditional on s below the circuit complexity of L.',
 excludes:'The unknown "find A" — that half is closed under the premise',
 open:'The EF proof of the transformation',
 bonds:'subsumes the set-existence part of Condition 2',
 fig:FIG.f13,reverse:'A paper showing the known set fails the required EF property'}"""
print('ly', old_ly in s)
s = s.replace(old_ly, new_ly, 1)

old_aw = """{id:'aw',label:'Algebrization',short:'AW 2009',status:'barrier',x:980,y:680,
 effect:'If this paid, a proof would survive algebraic extensions of oracles — the algebraic transfer would go through.',
 source:'Aaronson–Wigderson 2009',
 statement:'Algebrizing techniques cannot resolve P vs NP.',
 excludes:'The algebraic transfer of VP≠VNP by algebrizing means',
 open:'Non-algebrizing routes — one of the eight inclusion rules',
 bonds:'algebrizes the algebraic frame; rules out algebrizing transfer',
 fig:FIG.f6,reverse:'An opened paper whose technique is non-algebrizing'}"""
new_aw = """{id:'aw',label:'Algebrization (corrected scope)',short:'AW 2009',status:'barrier',x:980,y:680,
 effect:'If this paid, a proof would survive the asymmetric low-degree oracle extensions defined by AW — the stated barrier would be cleared.',
 source:'Aaronson–Wigderson, STOC 2008 / ACM ToCT 1(1) 2009; original opened',
 statement:'C subset D algebrizes iff C^A subset D^A-tilde for all A and low-degree extensions; C not subset D algebrizes iff C^A-tilde not subset D^A. Any P vs NP resolution needs non-algebrizing techniques. AW contains NO VP/VNP/permanent/algebra-to-bits transfer claim.',
 excludes:'Algebrizing techniques for P vs NP; the map\'s earlier algebra-transfer wording was an extrapolation, not an AW statement',
 open:'Non-algebrizing routes — one of the eight inclusion rules; AW lists stronger targets (NEXP vs P/poly, RP derandomization, superlinear NP lower bounds)',
 bonds:'rules out algebrizing techniques; does NOT by itself exclude the VP!=VNP transfer',
 fig:FIG.f6,reverse:'An opened paper whose technique is non-algebrizing'}"""
print('aw', old_aw in s)
s = s.replace(old_aw, new_aw, 1)

old_lev = "  source:'Levin, \"Average Case Complete Problems\", SIAM J. Comput. 1986; Goldreich, \"Average Case Complexity, Revisited\"; Impagliazzo–Levin, FOCS 1990',"
new_lev = "  source:'Levin, \"Average Case Complete Problems\", SIAM J. Comput. 15(1) 1986 (domination belongs here, not Levin 1973); Goldreich, Average Case Complexity Revisited; Impagliazzo–Levin, FOCS 1990. Levin 1973 universal search problems are a separate unmapped object',"
print('lev', old_lev in s)
s = s.replace(old_lev, new_lev, 1)

p.write_text(s, encoding='utf-8')
print('saved')
