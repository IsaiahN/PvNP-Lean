p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

old = '''def block_refs_heavy(b):
    t = block_text(b)
    return any(re.search(r"\\b" + re.escape(h) + r"\\b", t) for h in HEAVY)'''
new = '''FAM_SUPPLIED = HEAVY | {"headSigOk6_true", "F6s2_len", "F6s2_nodup", "F6s2_valid",
                        "resist6s2_l1_true", "F6s2idx", "restIdx6s2", "restSig6s2",
                        "headSig6", "headData6", "restData6s2", "cert6s2", "certLab6",
                        "p6", "censusClass6", "censusClass8", "cert8s2", "cert8s3",
                        "certLab8s2", "certLab8s3", "p8", "syntDom6", "syntMatch6",
                        "syntDom8", "syntMatch8", "c0gate6", "c0gate8"}
def block_refs_heavy(b):
    t = block_text(b)
    return any(re.search(r"\\b" + re.escape(h) + r"\\b", t) for h in FAM_SUPPLIED)'''
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("classifier fixed (the family-supplied set)")
