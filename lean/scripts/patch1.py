import re, sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_block5z.py'
src = open(p, encoding='utf-8').read()
subs = [
 # 1. iff-dot-notation needs parens
 ('A_("    (fun x h => Bool.and_eq_true.mp h |>.1)")',
  'A_("    (fun x h => ((Bool.and_eq_true).mp h).1)")'),
 # 2. h1 u (by simp) -> explicit mem_cons_of_mem
 ('A_("      have h1u := h1 u (by simp)")',
  'A_("      have h1u := h1 u (List.mem_cons_of_mem _ hu)")'),
 # 3. hv0's goal: simp with the rewrite
 ('A_("    exact fun u hu => bool_ne_true (hmem0 u hu)")',
  'A_("    exact fun u hu => (by simp [hmem0 u hu])")'),
 # 4. the sep bridge: hni needs beta reduction (both escape spellings)
 ('A_("    exact \\u27e8i, bool_bne hni\\u27e9")',
  'A_("    exact \\u27e8i, by simpa using hni\\u27e9")'),
 ('A_("    exact \u27e8i, bool_bne hni\u27e9")',
  'A_("    exact \u27e8i, by simpa using hni\u27e9")'),
]
for old, new in subs:
    if old in src:
        src = src.replace(old, new)
        print('applied:', repr(old[:50]))
    else:
        print('NOT FOUND:', repr(old[:50]))
open(p, 'w', encoding='utf-8').write(src)
print('written')
