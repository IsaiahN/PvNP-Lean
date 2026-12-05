import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()

# 1. add the drop-form flag to the Val spec
t = t.replace(
    '    "F6s3Val": [("F6s3_valid", None, "F6s3idx", P63_val, 46792, 500, "v4v3")],',
    '    "F6s3Val": [("F6s3_valid", None, "F6s3idx", P63_val, 46792, 500, "v4v3", True)],')

# 2. the unpack sites: 7-tuple everywhere
t = t.replace("(final_name, def_name, list_name, P, total, c, tag) = specs[0]",
              "(final_name, def_name, list_name, P, total, c, tag, dropform) = specs[0]")
t = t.replace("for (final_name, def_name, list_name, P, total, c, tag) in specs:",
              "for (final_name, def_name, list_name, P, total, c, tag, dropform) in specs:")

# 3. the chunk-group emit: branch on dropform
old_chunk = '''            for a in grp:
                ci = min(c, total - a)
                end = a + ci
                f.write(f"theorem {tag}_chunk_{a} : (List.range {ci}).all (fun t => {P} ({list_name}.getD ({a} + t) default)) = true := by decide\\n\\n")
                f.write(f"theorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {end} -> {P} ({list_name}.getD j default) = true := by\\n"
                        f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {tag}_chunk_{a}\\n\\n")'''
new_chunk = '''            if dropform:
                for a in grp:
                    ci = min(c, total - a)
                    f.write(f"theorem {tag}_chunk_{a} : (({list_name}.drop {a}).take {ci}).all {P} = true := by decide\\n\\n")
            else:
                for a in grp:
                    ci = min(c, total - a)
                    end = a + ci
                    f.write(f"theorem {tag}_chunk_{a} : (List.range {ci}).all (fun t => {P} ({list_name}.getD ({a} + t) default)) = true := by decide\\n\\n")
                    f.write(f"theorem {tag}_step_{a} : forall j : Nat, {a} <= j -> j < {end} -> {P} ({list_name}.getD j default) = true := by\\n"
                            f"  exact forall_of_range_chunk {P} default {list_name} {a} {ci} {tag}_chunk_{a}\\n\\n")'''
assert old_chunk in t
t = t.replace(old_chunk, new_chunk)

# 4. the chain-file emit: branch on dropform (the backward take_append_all_split chain)
old_chain = '''        f.write(f"theorem {tag}_base : forall j : Nat, j < 0 -> {P} ({list_name}.getD j default) = true :=\\n"
                f"  fun j hj => absurd hj (Nat.not_lt_zero j)\\n\\n")
        prev = f"{tag}_base"
        starts = list(range(0, total, c))
        for a in starts:
            ci = min(c, total - a)
            end = a + ci
            f.write(f"theorem {tag}_chain_{a} : forall j : Nat, j < {end} -> {P} ({list_name}.getD j default) = true := by\\n"
                    f"  exact forall_trans {P} default {list_name} {a} {end} (Nat.le_add_right {a} {ci}) {prev} {tag}_step_{a}\\n\\n")
            prev = f"{tag}_chain_{a}"'''
new_chain = '''        starts = list(range(0, total, c))
        if dropform:
            # the backward chain over drops: the last chunk's remnant IS its
            # elements; take_append_all_split composes one step back at a time.
            prev = None
            for a in reversed(starts):
                ci = min(c, total - a)
                if prev is None:
                    f.write(f"theorem {tag}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by decide\\n\\n")
                else:
                    f.write(f"theorem {tag}_chain_{a} : (({list_name}.drop {a}).all {P}) = true := by\\n"
                            f"  exact take_append_all_split {P} {list_name} {a} {ci} {tag}_chunk_{a} {prev}\\n\\n")
                prev = f"{tag}_chain_{a}"
        else:
            f.write(f"theorem {tag}_base : forall j : Nat, j < 0 -> {P} ({list_name}.getD j default) = true :=\\n"
                    f"  fun j hj => absurd hj (Nat.not_lt_zero j)\\n\\n")
            prev = f"{tag}_base"
            for a in starts:
                ci = min(c, total - a)
                end = a + ci
                f.write(f"theorem {tag}_chain_{a} : forall j : Nat, j < {end} -> {P} ({list_name}.getD j default) = true := by\\n"
                        f"  exact forall_trans {P} default {list_name} {a} {end} (Nat.le_add_right {a} {ci}) {prev} {tag}_step_{a}\\n\\n")
                prev = f"{tag}_chain_{a}"'''
assert old_chain in t
t = t.replace(old_chain, new_chain)

# 5. the final emit for the drop form: chain_0 : ((l.drop 0).all P) = true,
# defeq to (l.all P) = true
old_final1 = '''        if m["defn"] is not None:
            f.write(f"theorem {m['final']} : {m['defn']} = true := by\\n"
                    f"  unfold {m['defn']}\\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\\n")
        else:
            f.write(f"theorem {m['final']} : ({list_name}.all {P}) = true := by\\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\\n")'''
new_final1 = '''        if dropform:
            f.write(f"theorem {m['final']} : ({list_name}.all {P}) = true := {tag}_chain_0\\n")
        elif m["defn"] is not None:
            f.write(f"theorem {m['final']} : {m['defn']} = true := by\\n"
                    f"  unfold {m['defn']}\\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\\n")
        else:
            f.write(f"theorem {m['final']} : ({list_name}.all {P}) = true := by\\n"
                    f"  exact all_from_getD_forall {P} default {list_name} {prev}\\n")'''
assert old_final1 in t
t = t.replace(old_final1, new_final1)

open(p, "w", encoding="utf-8").write(t)
print("generator patched: the Val family is drop-form (take_append_all_split)")
