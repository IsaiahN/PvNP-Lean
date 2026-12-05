p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QDefsPart3.lean"
t = open(p, encoding="utf-8").read()

# replace the monolithic F6s3_len decide with per-chunk length lemmas + the chain
old = "theorem F6s3_len : F6s3idx.length = 46792 := by decide"
new_lines = []
for K in range(24):
    lenK = 792 if K == 23 else 2000
    new_lines.append(f"theorem F6s3idx_c{K}_len : F6s3idx_c{K}.length = {lenK} := by decide")
# the append chain: each append step adds 2000 (or 792 for the last)
chain_parts = []
for K in range(24):
    lenK = 792 if K == 23 else 2000
    if K == 0:
        chain_parts.append(f"F6s3idx_c0_len")
    else:
        prev_total = sum((792 if k2 == 23 else 2000) for k2 in range(K))
        chain_parts.append(f"F6s3idx_c{K}_len")
# the chain: use List.length_append iteratively
sum_terms = " + ".join([f"F6s3idx_c{K}.length" for K in range(24)])
# compute the sum: 23*2000 + 792 = 46792
sum_val = 23 * 2000 + 792
chain_proof = "by\n"
chain_proof += "  rw [F6s3idx]\n"
for K in range(23):
    chain_proof += f"  rw [List.length_append]\n"
chain_proof += f"  -- the sum: {' + '.join([f'F6s3idx_c{K}.length' for K in range(24)])}\n"
for K in range(24):
    lenK = 792 if K == 23 else 2000
    chain_proof += f"  rw [F6s3idx_c{K}_len]\n"
chain_proof += f"  -- the sum: {sum_terms} = {sum_val}\n"
chain_proof += "  omega" if "omega" in dir() else f"  -- the arithmetic\n  rfl"

new = "\n".join(new_lines) + "\n\ntheorem F6s3_len : F6s3idx.length = 46792 := " + chain_proof
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("Part3 F6s3_len fixed (per-chunk length lemmas + the chain)")
