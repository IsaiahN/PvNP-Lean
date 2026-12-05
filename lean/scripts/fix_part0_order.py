p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QDefsPart0.lean"
t = open(p, encoding="utf-8").read()

# extract the WinComplete6s2 block (from its docstring start to the blank before Fpair6s2's docstring)
i_wc = t.index("/-- **THE WINDOW'S COMPLETENESS")
j_wc = t.index("/-- **THE EMITTED (F)-CLASS's PAIRS", i_wc)
wc_block = t[i_wc:j_wc]

# extract the Fpair6s2/Fpairs6s2 block (from its docstring to the blank before F6s2_err's docstring)
i_fp = t.index("/-- **THE EMITTED (F)-CLASS's PAIRS")
j_fp = t.index("/-- The emitted pairs' per-pair DATUM", i_fp)
fp_block = t[i_fp:j_fp]

# swap: Fpair6s2/Fpairs6s2 first, then WinComplete6s2
t = t[:i_wc] + fp_block + "\n" + wc_block + t[j_fp:]
open(p, "w", encoding="utf-8").write(t)
print("Part0 reordered: Fpair6s2/Fpairs6s2 before WinComplete6s2")
