p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QFixRestSig.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# fix line 3: Block5qDataDefs -> B5QDataDefsAll (the split umbrella)
for i, ln in enumerate(lines):
    if "import LeanReceipts.Block5qDataDefs" in ln:
        lines[i] = ln.replace("Block5qDataDefs", "B5QDataDefsAll")
        break

# remove the corrupted docstring block (lines 5-7 area: the nested /-- /- mess)
clean = []
skip_doc = False
for ln in lines:
    if ln.strip().startswith("/- /--"):
        skip_doc = True
        continue
    if skip_doc and ln.strip() == "/-":
        skip_doc = False
        continue
    clean.append(ln)

open(p, "w", encoding="utf-8").write("\n".join(clean))
print("header cleaned (the import fixed + the corrupted docstring removed)")
