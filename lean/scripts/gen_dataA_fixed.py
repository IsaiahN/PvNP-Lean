import re

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeQ_dataA.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeQ_dataA_fixed.lean"
text = open(src, encoding="utf-8").read()

# 1. STRIP the heavy/false one-liner theorems (the chunked replacements supply
#    the SAME NAMES for the consumed ones; the unconsumed false/dead ones are
#    replaced by the exhibit refutation; F6s2_nodup is an O(n^2) decide with
#    zero consumers - removed from the compiling file, noted in the ledger).
strip = ["restSigOk6s2_true", "F6s2_err_true", "F6s2_sound_true",
         "resist6s2_l2_true", "F6s2_nodup"]
for name in strip:
    text = re.sub(rf"^theorem {name} : .*= true := by decide\s*$",
                  f"-- [dataA-fix] `{name}` moved to the chunked/exhibit form below",
                  text, flags=re.M)

# 2. The chunk plans: (final theorem name, def name, list expr, predicate, total, chunk)
P_rest = ("(fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && "
          "((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && "
          "((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && "
          "((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && "
          "((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && "
          "(e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))")
P_err = "(fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)"
P_sound = ("(fun pr => (List.range 5).all (fun k => "
           "evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))")

plans = [
    ("restSigOk6s2_true", "restSigOk6s2", "restData6s2", P_rest, 6747, 250),
    ("F6s2_err_true", "F6s2_err", "Fpairs6s2", P_err, 2716, 200),
    ("F6s2_sound_true", "F6s2_sound", "Fpairs6s2", P_sound, 2716, 200),
]

out = [text]

out.append("""
/- ============================================================
THE DATAA FIX (the main session, run 592): the VM diagnostic proved the
claims TRUE (resist8s2/s3 at 298/true/true; headSigOk6/restSigOk6s2 true;
resist6s2_l2 FALSE - 22 cert-correct 2-gate rest reps, exhibits banked
below). The failure was never the mathematics: it is the KERNEL PROOF-TERM
SIZE of one monolithic `by decide` (no sharing; the kernel re-evaluates
everything). THE FIX: per-chunk `by decide` theorems (each kernel term
small) + one generic split lemma proved by induction. The chunked
theorems carry the ORIGINAL names, so every downstream consumer is
unchanged. The false `resist6s2_l2_true` is replaced by the
falsifier-as-theorem exhibit. `F6s2_nodup` (O(n^2) decide, zero
consumers) is removed from the compiling file - restorable on demand.
============================================================ -/

theorem all_append_true' {α : Type} (P : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).all P = (l1.all P && l2.all P) := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.all_cons, ih]

theorem take_append_all_split {α : Type} (P : α → Bool) (l : List α) (a c : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).all P) = true) :
    ((l.drop a).all P) = true := by
  have hd : l.drop a = (l.drop a).take c ++ l.drop (a + c) := List.take_append_drop' c _
  rw [hd, all_append_true' P, h1, h2]; rfl
""")

for final_name, def_name, lexpr, P, total, c in plans:
    out.append(f"\n/- THE CHUNKED PROOF OF {final_name} ({total} elements, chunks of {c}). -/\n")
    starts = list(range(0, total, c))
    out.append(f"\ntheorem {def_name}_chain_last : (({lexpr}).drop {total}).all {P} = true := rfl\n")
    prev = f"{def_name}_chain_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        thm = f"{def_name}_chunk_{a}"
        out.append(f"\ntheorem {thm} : (({lexpr}).drop {a}).take {ci} |>.all {P} = true := by decide\n")
        out.append(f"\ntheorem {def_name}_drop_{a} : (({lexpr}).drop {a}).all {P} = true := by\n"
                   f"  exact take_append_all_split {P} ({lexpr}) {a} {ci} {thm} {prev}\n")
        prev = f"{def_name}_drop_{a}"
    out.append(f"\ntheorem {final_name} : {def_name} = true := {prev}\n")

out.append("""
/- THE L2 FALSIFIER-AS-THEOREM (the honest replacement for the false
`resist6s2_l2_true`: the VM diagnostic found 22 cert-correct 2-gate rest
reps; the exhibit is the rep at position 577 - the kernel term is tiny). -/

def l2Ex6s2 : (Nat × Nat) × List Bool := restData6s2.getD 577 (0, 0)

theorem l2Ex6s2_correct : (List.range 5).all (fun k =>
    evalRich (restOf6s2 l2Ex6s2.1) (cert6s2.getD k []) == atB certLab6 k) = true := by
  decide

theorem resist6s2_l2_exhibited : ∃ e ∈ restData6s2,
    (List.range 5).all (fun k =>
      evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k) := by
  refine ⟨l2Ex6s2, List.getD_mem _, l2Ex6s2_correct⟩
""")

open(dst, "w", encoding="utf-8").write("".join(out))
print("written", dst)
