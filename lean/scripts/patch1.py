import io, sys
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_block5z.py'
src = open(p, encoding='utf-8').read()
subs = [
 ('A_("          = as.filter (fun a => termSat t a) := List.filter_cons_of_neg h")',
  'A_("          = as.filter (fun a => termSat t a) := List.filter_cons_of_neg (by simp [h])")'),
 ('A_("    . rw [List.filter_cons_of_neg hq]")', None),
 ('A_("    \u00b7 rw [List.filter_cons_of_neg hq]")',
  'A_("    \u00b7 rw [List.filter_cons_of_neg (by simp [hq])]")'),
 ('A_("      \u00b7 rw [List.filter_cons_of_neg hp]")',
  'A_("      \u00b7 rw [List.filter_cons_of_neg (by simp [hp])]")'),
 ('A_("    \u00b7 rw [List.filter_cons_of_neg hp]")',
  'A_("    \u00b7 rw [List.filter_cons_of_neg (by simp [hp])]")'),
 ('A_("        | false => simp [hx]")', 'A_("        | false => simp")'),
]
for old, new in subs:
    if new is None:
        continue
    if old in src:
        src = src.replace(old, new)
        print('applied:', old[:60])
    else:
        print('NOT FOUND:', old[:60])
open(p, 'w', encoding='utf-8').write(src)
