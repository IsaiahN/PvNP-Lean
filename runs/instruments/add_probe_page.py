import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\publish_repo.py"
t = open(p, encoding="utf-8").read()
if "falsifier_probe_design.html" in t:
    print("already listed")
else:
    anchor = "'scan_universal_statement.html',"
    assert anchor in t, "site anchor miss"
    t = t.replace(anchor, anchor + " 'falsifier_probe_design.html',", 1)
    open(p, "w", encoding="utf-8").write(t)
    print("falsifier_probe_design added to the site list")
