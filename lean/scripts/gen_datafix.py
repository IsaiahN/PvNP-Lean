import re

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
text = open(src, encoding="utf-8").read()

g6 = "(fun e => (Fhead6s3 e, Frest6s3 e))"
P_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
P_sound = ("(fun pr => (List.range 5).all (fun k => "
           "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")
P_val = ("(fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && "
         "e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)")
g_f63 = "(fun e => (Fhead6s3 e, Frest6s3 e))"

MACHINERY = """
/- ============================================================
THE DATAFIX (the main session, run 592): the VM diagnostics proved the claims
TRUE (resist8s2/s3_l1: 298/true/true via #eval; headSigOk6/restSigOk6s2:
true; resist6s2_l2 FALSE - 22 cert-correct 2-gate rest reps, exhibits banked
below). The builds never died on the mathematics: they died on the KERNEL
PROOF-TERM SIZE of monolithic `by decide` over the emitted classes (the
kernel re-evaluates without sharing). THE FIX: per-chunk `by decide`
theorems (each kernel term bounded) + one generic split machinery proved by
induction. The chunked theorems carry the ORIGINAL names, emitted IN PLACE
of the stripped monoliths (declaration order preserved for the consumers).
============================================================ -/

theorem all_append_true' {Î± : Type} (P : Î± â†’ Bool) (l1 l2 : List Î±) :
    (l1 ++ l2).all P = (l1.all P && l2.all P) := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.all_cons, ih]

theorem take_append_all_split {Î± : Type} (P : Î± â†’ Bool) (l : List Î±) (a c : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).all P) = true) :
    ((l.drop a).all P) = true := by
  have hd : l.drop a = (l.drop a).take c ++ l.drop (a + c) := List.take_append_drop' c _
  rw [hd, all_append_true' P, h1, h2]; rfl

theorem map_append_true {Î± Î² : Type} (f : Î± â†’ Î²) (l1 l2 : List Î±) :
    (l1 ++ l2).map f = (l1.map f ++ l2.map f) := List.map_append f l1 l2
"""

def chain_block(name, lexpr, P, total, c, def_name=None):
    """Chunks of `c` from the back; the final theorem carries `name`.
    If def_name is given, the final statement is `def_name = true`."""
    out = []
    starts = list(range(0, total, c))
    last_expr = f"(({lexpr}).drop {total}).all {P}"
    out.append(f"\ntheorem {name}_chain_last : {last_expr} = true := rfl\n")
    prev = f"{name}_chain_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        out.append(f"\ntheorem {name}_chunk_{a} : ((({lexpr}).drop {a}).take {ci} |>.all {P}) = true := by decide\n")
        out.append(f"\ntheorem {name}_drop_{a} : (({lexpr}).drop {a}).all {P} = true := by\n"
                   f"  exact take_append_all_split {P} ({lexpr}) {a} {ci} {name}_chunk_{a} {prev}\n")
        prev = f"{name}_drop_{a}"
    if def_name:
        out.append(f"\ntheorem {name} : {def_name} = true := {prev}\n")
    else:
        out.append(f"\ntheorem {name} : ({lexpr}).all {P} = true := {prev}\n")
    return "".join(out)

# ---- the replacement blocks (emitted IN PLACE at each strip site) ----
block_restSig = chain_block("restSigOk6s2_true", "restData6s2",
    ("(fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && "
     "((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && "
     "((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && "
     "((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && "
     "((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && "
     "(e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))"), 6747, 250)

block_F6s2_err = chain_block("F6s2_err_true", "Fpairs6s2",
    "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)", 2716, 200)
block_F6s2_snd = chain_block("F6s2_sound_true", "Fpairs6s2",
    "(fun pr => (List.range 5).all (fun k => "
    "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))", 2716, 200)

block_l2 = """
/- THE L2 FALSIFIER-AS-THEOREM: the VM diagnostic found 22 cert-correct
2-gate rest reps in restData6s2 (positions 577, 579, 1003, 1005, ...). The
named form was over-ambitious; the exhibit is the rep at position 577 - a
2-gate rest, the kernel term tiny. -/

def l2Ex6s2 : (Nat Ã— Nat) Ã— List Bool := restData6s2.getD 577 (0, 0)

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide

theorem resist6s2_l2_exhibited : âˆƒ e âˆˆ restData6s2,
    (List.range 5).all (fun k =>
      evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k) := by
  refine âŸ¨l2Ex6s2, List.getD_mem _, l2Ex6s2_correctâŸ©
"""

def f63_block(tag, P, c_sub, final_thm_name, def_name):
    """The F6s3 chunked proofs for one tag (err/snd), emitted inline."""
    out = []
    for K in range(24):
        lenK = 792 if K == 23 else 2000
        ml = f"F6s3idx_c{K}.map g"
        starts = list(range(0, lenK, c_sub))
        last = f"F6s3_{tag}_K{K}_last"
        out.append(f"\ntheorem {last} : (({ml}).drop {lenK}).all {P} = true := rfl\n")
        prev = last
        for a in reversed(starts):
            ci = min(c_sub, lenK - a)
            out.append(f"\ntheorem F6s3_{tag}_K{K}_p{a} : ((({ml}).drop {a}).take {ci} |>.all {P}) = true := by decide\n")
            out.append(f"\ntheorem F6s3_{tag}_K{K}_d{a} : (({ml}).drop {a}).all {P} = true := by\n"
                       f"  exact take_append_all_split {P} ({ml}) {a} {ci} F6s3_{tag}_K{K}_p{a} {prev}\n")
            prev = f"F6s3_{tag}_K{K}_d{a}"
        out.append(f"\ntheorem F6s3_{tag}_K{K} : ({ml}).all {P} = true := {prev}\n")
    rws_map = " ".join(["rw [map_append_true];"] * 23)
    rw_alls = " ".join([f"rw [all_append_true' {P}];"] * 23)
    rw_k = ", ".join([f"F6s3_{tag}_K{K}" for K in range(24)])
    out.append(f"""
theorem F6s3_{tag}_map_all : F6s3idx.map {g_f63} |>.all {P} = true := by
  unfold F6s3idx
  {rws_map}
  {rw_alls}
  rw [{rw_k}]
  rfl

theorem {final_thm_name} : {def_name} = true := by
  unfold {def_name} Fpairs6s3
  exact F6s3_{tag}_map_all
""")
    return "".join(out)

block_F6s3_err = f63_block("err", P_err, 200, "F6s3_err_true", "F6s3_err")
block_F6s3_snd = f63_block("snd", P_sound, 200, "F6s3_sound_true", "F6s3_sound")

block_F6s3_val = chain_block("F6s3_valid", "F6s3idx", P_val, 46792, 500)

# ---------- APPLY THE IN-PLACE REPLACEMENTS ----------
# order matters: F6s3_valid's multi-line strip FIRST (it contains the others'
# pattern substrings? no - distinct names; but do the multi-line one first to
# avoid the one-liner regex matching inside it), then the one-liners.
text, n = re.subn(r"theorem F6s3_valid : \(F6s3idx\.all[\s\S]*?\)\) = true := by decide",
                  lambda m: block_F6s3_val, text, flags=re.M)
print("F6s3_valid replaced:", n)

# the machinery goes before the FIRST stripped theorem (restSigOk6s2_true's site)
first = True
for name in ["restSigOk6s2_true", "F6s2_err_true", "F6s2_sound_true", "resist6s2_l2_true"]:
    repl = (MACHINERY if first else "") + {
        "restSigOk6s2_true": block_restSig,
        "F6s2_err_true": block_F6s2_err,
        "F6s2_sound_true": block_F6s2_snd,
        "resist6s2_l2_true": block_l2,
    }[name]
    text, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                      lambda m, r=repl: r, text, flags=re.M)
    print(f"{name} replaced:", n)
    first = False

# the F6s3 blocks go at their stripped sites (after the machinery, in place)
for name, blk in [("F6s3_err_true", block_F6s3_err), ("F6s3_sound_true", block_F6s3_snd)]:
    text, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                      lambda m, r=blk: r, text, flags=re.M)
    print(f"{name} replaced:", n)

open(dst, "w", encoding="utf-8").write(text)
print("written", dst)


