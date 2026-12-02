from pathlib import Path

p = Path('gen_rung5.py')
s = p.read_text(encoding='utf-8')

# 1. the escape-text A8 references -> Cert5
esc = '\\' + 'u2208 A8'
n1 = s.count(esc)
s = s.replace(esc, '\\' + 'u2208 Cert5')
n2 = s.count("simp [A8]")
s = s.replace('simp [A8]', 'simp [Cert5]')

# 2. insert the EXISTING dict after the USED_OFF line
anchor = "USED_OFF = sorted({PAIR_TARGET[k] for k in PAIR_TARGET})"
assert anchor in s, 'USED_OFF anchor missing'
s = s.replace(anchor, anchor + "\nEXISTING = {('b', 'a3'): 'geo_b_a3', ('b', 'a4'): 'geo_b_a4', ('a3', 'a4'): 'geo_a3_a4'}")

# 3. skip the existing-pair lemmas in the emission loop
loop_anchor = "        tgt_name = PAIR_TARGET[(xi, xj)]\n        r = OFF[tgt_name]"
assert loop_anchor in s, 'loop anchor missing'
s = s.replace(loop_anchor,
              "        if (xi, xj) in EXISTING:\n            continue\n"
              "        tgt_name = PAIR_TARGET[(xi, xj)]\n        r = OFF[tgt_name]")

# 4. the close() uses the existing lemma names where available
close_anchor = "    geoname = f\"geo_{xi}_{xj}\""
assert close_anchor in s, 'close anchor missing'
s = s.replace(close_anchor,
              "    geoname = EXISTING.get((xi, xj), f\"geo_{xi}_{xj}\")")

p.write_text(s, encoding='utf-8')
print('fixed: escapes', n1, '| simp', n2, '| EXISTING inserted, loop guarded, close patched')
