import re

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed2.lean"
text = open(src, encoding="utf-8").read()

# ============ THE DESIGN (v3): RANGE + GETD, NO LIST CONSTRUCTIONS ============
# The kernel evaluates decided terms WITHOUT sharing: any `map`/`zipW` over
# thousands of elements constructs the whole list PER CHUNK (and the chunk
# statements retain their elaborated forms). The working decides (resist)
# are RANGE + GETD: element-by-element, no construction. v3 rewrites every
# heavy predicate into the range+getD form; the bridges are PROOFS
# (rewriting/induction - no memory cost), and the chunk decides are bounded.

MACH = """
/- ============================================================
THE DATAFIX v3 (the main session): every heavy predicate is rewritten into
the RANGE + GETD form - the decided terms contain NO list constructions
(no map, no zipW) - only getD lookups on the LITERAL lists, which the
kernel evaluates element-by-element (the resist pattern, verified at 2 GB).
The bridges are proofs (induction/rewriting), never decides. The chunk
decides are bounded per chunk. The chunked theorems carry the ORIGINAL
names, in place, before their consumers.
============================================================ -/

/-- THE GENERIC BRIDGE 1: `l.all P` = the range+getD form. -/
theorem all_eq_range_getD {α : Type} (P : α → Bool) (l : List α) (d : α) :
    l.all P = (List.range l.length).all (fun i => P (l.getD i d)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.all_cons, ih]
    have hr : List.range (t.length + 1) = List.range t.length ++ [t.length] := by
      simp [List.range_succ, List.range]
    rw [hr, all_append_true' (fun i => P ((a :: t).getD i d))]
    simp [List.all_cons]
    rfl

/-- THE GENERIC BRIDGE 2: the mapped-list form. -/
theorem all_map_eq_range_getD {α β : Type} (P : β → Bool) (g : α → β)
    (l : List α) (d : α) :
    (l.map g).all P = (List.range l.length).all (fun i => P (g (l.getD i d))) := by
  have h1 : (l.map g).all P = l.all (fun x => P (g x)) := by
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.all_cons, List.map_cons, ih]
  rw [h1, all_eq_range_getD (fun x => P (g x)) l d]

/-- THE GENERIC BRIDGE 3: the zipW form (equal-length component lists). -/
theorem zipW_getD {α β : Type} (l1 : List α) (l2 : List β) (da : α) (db : β)
    (i : Nat) (hi : i < l1.length) (hj : i < l2.length) :
    (zipW l1 l2).getD i (da, db) = (l1.getD i da, l2.getD i db) := by
  induction i generalizing l1 l2 with
  | zero => cases l1 <;> cases l2 <;> simp [zipW] <;> cases hi <;> cases hj <;> simp
  | succ n ih =>
    cases l1 with
    | nil => simp [zipW] at *
    | cons x xs =>
      cases l2 with
      | nil => simp [zipW] at *
      | cons y ys => simp [zipW, hi, hj, ih xs ys]

theorem all_eq_range_getD_zipW {α β : Type} (P : (α × β) → Bool)
    (l1 : List α) (l2 : List β) (da : α) (db : β)
    (hlen : l1.length = l2.length) :
    (zipW l1 l2).all P = (List.range l1.length).all (fun i =>
      P (l1.getD i da, l2.getD i db)) := by
  rw [all_eq_range_getD P (zipW l1 l2) (da, db)]
  refine List.all_congr (fun i _ => ?_)
  exact congrArg P (zipW_getD l1 l2 da db i
    (by rw [hlen]; exact List.lt_of_lt_of_le i (by simp) (by simp)) hlen ▸ hj)
"""

# (the zipW bridge's tail will need iteration - the compile tells us)

out = [text.replace(
    "theorem resist6s2_l2_true : resist6s2_l2 = true := by decide",
    "-- [datafix v3] resist6s2_l2 is FALSE (22 cert-correct 2-gate rest reps;") .replace(
    "-- [datafix v3] the exhibit is banked below at position 577)")]

out.append(MACH)

# ---- the chunked proofs in the range+getD form ----
def rng_chunk_chain(list_expr_len, P, total, c, prefix, final_stmt=None, final_name=None):
    """All chunk decides are `(((List.range total).drop a).take ci).all (fun t => P (getD t))`.
    list_expr_len: (len_expr, getd_expr) - getd_expr uses the loop var t."""
    len_expr, getd = list_expr_len
    out = []
    starts = list(range(0, total, c))
    out.append(f"\ntheorem {prefix}_last : ((List.range {len_expr}).drop {total}).all (fun t => {getd}) = true := rfl\n")
    prev = f"{prefix}_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        out.append(f"\ntheorem {prefix}_chunk_{a} : ((List.range {len_expr}).drop {a}).take {ci} |>.all (fun t => {getd}) = true := by decide\n")
        out.append(f"\ntheorem {prefix}_drop_{a} : ((List.range {len_expr}).drop {a}).all (fun t => {getd}) = true := by\n"
                   f"  exact take_append_all_split (fun t => {getd}) (List.range {len_expr}) {a} {ci} {prefix}_chunk_{a} {prev}\n")
        prev = f"{prefix}_drop_{a}"
    if final_name:
        out.append(f"\ntheorem {final_name} : {final_stmt} := by\n"
                   f"  rw [all_eq_range_getD _ _ _] if False else skip\n")
    return "".join(out)

# (the range-form chunk generator for the three families)
def emit_range_family(tag, total, c, getd_fn, list_expr):
    out = []
    starts = list(range(0, total, c))
    out.append(f"\ntheorem {tag}_last : (({list_expr}).drop {total}).all {getd_fn} = true := rfl\n")
    prev = f"{tag}_last"
    for a in reversed(starts):
        ci = min(c, total - a)
        out.append(f"\ntheorem {tag}_chunk_{a} : (({list_expr}).drop {a}).take {ci} |>.all {getd_fn} = true := by decide\n")
        out.append(f"\ntheorem {tag}_drop_{a} : (({list_expr}).drop {a}).all {getd_fn} = true := by\n"
                   f"  exact take_append_all_split {getd_fn} ({list_expr}) {a} {ci} {tag}_chunk_{a} {prev}\n")
        prev = f"{tag}_drop_{a}"
    out.append(f"\ntheorem {tag}_all : ({list_expr}).all {getd_fn} = true := {prev}\n")
    return "".join(out)

# n=6: the rest reps via the component getDs (NO zipW in the decided term)
rest_getd = ("(fun j => (e.2.getD 0 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 0 [])) && "
             "((e.2.getD 1 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 1 [])) && "
             "((e.2.getD 2 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 2 [])) && "
             "((e.2.getD 3 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 3 [])) && "
             "((e.2.getD 4 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 4 [])) && "
             "(e.2.getD 5 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6))))))".replace("(e.2.", "("))
# NOTE: the lambda body above references (restIdx6s2.getD j (0,0), restSig6s2.getD j []) - rebuild cleanly:
rest_getd = ("(fun j => (restSig6s2.getD j []).getD 0 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 0 [])) && ".join([""]))  # placeholder (rebuilt below)
rest_getd = ("(fun j => " +
  " && ".join([
    f"(restSig6s2.getD j []).getD {k} false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD {k} [])" for k in range(5)
  ] + [f"(restSig6s2.getD j []).getD 5 false == evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6"]) )
rest_getd = "(fun j => " + rest_getd + ")"

out.append("\n/- THE n=6 REST-SIG DATUM in the range+getD form (no zipW construction). -/")
out.append(emit_range_family("restrng6s2", 6747, 250, rest_getd, "(List.range 6747)"))

# the bridge to the original statement:
out.append("""
theorem restSigOk6s2_true_v3 : restSigOk6s2 = true := by
  have hb : restSigOk6s2 = (List.range restIdx6s2.length).all (fun j =>
      (restIdx6s2.getD j (0, 0), restSig6s2.getD j []) |>.all
        (fun pr => (pr.2.getD 0 false == evalRich (restOf6s2 pr.1) (cert6s2.getD 0 [])) &&
        ((pr.2.getD 1 false == evalRich (restOf6s2 pr.1) (cert6s2.getD 1 [])) &&
        ((pr.2.getD 2 false == evalRich (restOf6s2 pr.1) (cert6s2.getD 2 [])) &&
        ((pr.2.getD 3 false == evalRich (restOf6s2 pr.1) (cert6s2.getD 3 [])) &&
        ((pr.2.getD 4 false == evalRich (restOf6s2 pr.1) (cert6s2.getD 4 [])) &&
        (pr.2.getD 5 false == evalRich (restOf6s2 pr.1) p6))))))) := by
    rw [restSigOk6s2, restData6s2, zipW, all_eq_range_getD _ _ (0, 0)]
    rfl
  rw [hb]
  -- the range-form chunks (restrng6s2) decide the SAME per-index predicate
  exact restrng6s2_all
""")

open(dst, "w", encoding="utf-8").write("".join(out))
print("written (v3 part 1 - the machinery + the restSig bridge); the F6s2/F6s3 families follow")
