import re
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_block5z.py'
src = open(p, encoding='utf-8').read()

# debug the PIGGEONHOLE anchor
for i, line in enumerate(src.split('\n')):
    if 'PIGGEONHOLE' in line:
        print('line', i + 1, repr(line[:80]))

# --- replace the two filter lemmas (anchored on their theorem lines)
m1 = re.search(r'^A_\("theorem filter_nested_le.*$', src, re.M)
m3 = re.search(r'^A_("?)(.*?)theorem resistsFullwidth_of_onSpread', src)
# find the doc-comment start before resistsFullwidth_of_onSpread
m_res = src.index('A_("/-- **THE RESISTANCE CARRIER')
start = m1.start()
end = m_res
print('cut:', start, end)
new_block = (
 'A_("theorem filter_nested_le (l : List (List Bool)) (p q : List Bool \u2192 Bool) :")\n'
 'A_("    ((l.filter q).filter p).length \\u2264 (l.filter p).length := by")\n'
 'A_("  induction l with")\n'
 'A_("  | nil => simp")\n'
 'A_("  | cons a as ih =>")\n'
 'A_("    cases hq : q a <;> cases hp : p a <;>")\n'
 'A_("      simp [List.filter_cons, hq, hp, ih] <;> omega")\n'
 'A_("")\n'
 'A_("theorem filter_le_len (l : List (List Bool)) (p q : List Bool \u2192 Bool)")\n'
 'A_("    (h : \\u2200 x, p x = true \\u2192 q x = true) :")\n'
 'A_("    (l.filter p).length \\u2264 (l.filter q).length := by")\n'
 'A_("  induction l with")\n'
 'A_("  | nil => simp")\n'
 'A_("  | cons a as ih =>")\n'
 'A_("    cases hp : p a <;> simp [List.filter_cons, hp, ih, h a hp] <;> omega")\n'
 'A_("")\n'
)
src = src[:start] + new_block + src[end:]
print('filter lemmas replaced')

# --- the pigeon: generalize over ons (the IH must apply to the split filter)
m3 = re.search(r'^A_\("/-- THE COUNTING PIGGEONHOLE.*$', src, re.M)
m4 = re.search(r'^A_\("/-- \*\*THE RESISTANCE CARRIER.*$', src, re.M)
print('pigeon anchors:', m3 is not None, m4 is not None)
new_pigeon = (
 'A_("/-- THE COUNTING PIGGEONHOLE (the resistance carrier\'s arithmetic): terms")\n'
 'A_("each firing on at most one ON point cover at most one ON point each (the")\n'
 'A_("induction generalizes over the ON list — the IH is consumed on the split).")\n'
 'A_("-/")\n'
 'A_("theorem pigeon_count (terms : List (List Lit)) :")\n'
 'A_("    \\u2200 ons : List (List Bool),")\n'
 'A_("      (\\u2200 t \\u2208 terms, (ons.filter (fun a => termSat t a)).length \\u2264 1) \\u2192")\n'
 'A_("      (\\u2200 a \\u2208 ons, terms.any (fun t => termSat t a) = true) \\u2192")\n'
 'A_("      ons.length \\u2264 terms.length := by")\n'
 'A_("  induction terms with")\n'
 'A_("  | nil =>")\n'
 'A_("    intro ons _ h2")\n'
 'A_("    cases ons with")\n'
 'A_("    | nil => simp")\n'
 'A_("    | cons b bs =>")\n'
 'A_("      have hh := h2 b (by simp)")\n'
 'A_("      simp at hh")\n'
 'A_("  | cons t ts ih =>")\n'
 'A_("    intro ons h1 h2")\n'
 'A_("    have hP1 : (ons.filter (fun a => termSat t a)).length \\u2264 1 :=")\n'
 'A_("      h1 t (by simp)")\n'
 'A_("    have hsplit := filter_split_length ons t")\n'
 'A_("    have h1\' : \\u2200 u \\u2208 ts,")\n'
 'A_("        ((ons.filter (fun a => !(termSat t a))).filter (fun a => termSat u a)).length \\u2264 1 :=")\n'
 'A_("      by")\n'
 'A_("      intro u hu")\n'
 'A_("      have h1u := h1 u (by simp)")\n'
 'A_("      exact le_trans (filter_nested_le ons (fun a => termSat u a)")\n'
 'A_("        (fun a => !(termSat t a))) h1u")\n'
 'A_("    have h2\' : \\u2200 a \\u2208 (ons.filter (fun a => !(termSat t a))),")\n'
 'A_("        ts.any (fun u => termSat u a) = true := by")\n'
 'A_("      intro a ha")\n'
 'A_("      obtain \\u27e8ha_mem, hna\\u27e9 := List.mem_filter.mp ha")\n'
 'A_("      have ht\' : termSat t a = false := by")\n'
 'A_("        cases hh : termSat t a")\n'
 'A_("        \\u00b7 rfl")\n'
 'A_("        \\u00b7 rw [hh] at hna; simp at hna")\n'
 'A_("      rcases List.any_eq_true.mp (h2 a ha_mem) with \\u27e8u, hu, hf\\u27e9")\n'
 'A_("      rcases List.mem_cons.mp hu with rfl | hu\'")\n'
 'A_("      \\u00b7 exact absurd hf (by rw [ht\']; simp)")\n'
 'A_("      \\u00b7 exact List.any_eq_true.mpr \\u27e8u, hu\', hf\\u27e9")\n'
 'A_("    have hih := ih (ons.filter (fun a => !(termSat t a))) h1\' h2\'")\n'
 'A_("    rw [hsplit, List.length_cons]")\n'
 'A_("    omega")\n'
 'A_("")\n'
)
src = src[:m3.start()] + new_pigeon + src[m4.start():]
print('pigeon replaced')

# --- the caller's argument order
src = src.replace('A_("  have hcnt := pigeon_count ons terms h1 h2")',
                  'A_("  have hcnt := pigeon_count terms ons h1 h2")')

# --- hfire's show-form fix
old_hfire = ('A_("    have hfire : onSpreadFire ons t = true := by")\n'
             'A_("      show (1 < (ons.filter (fun a => termSat t a)).length) = true")\n'
             'A_("      rw [decide_eq_true_eq]")\n'
             'A_("      omega")')
new_hfire = ('A_("    have hfire : onSpreadFire ons t = true := by")\n'
             'A_("      simp only [onSpreadFire, decide_eq_true_eq]")\n'
             'A_("      omega")')
if old_hfire in src:
    src = src.replace(old_hfire, new_hfire)
    print('hfire fixed')
else:
    print('hfire NOT FOUND')

open(p, 'w', encoding='utf-8').write(src)
print('done')
