import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\publish_repo.py"
t = open(p, encoding="utf-8").read()
if "scan_universal_statement.html" in t:
    print("already listed")
else:
    anchor = "'validation_package.html',"
    assert anchor in t, "site anchor miss"
    t = t.replace(anchor, anchor + " 'scan_universal_statement.html',", 1)
    open(p, "w", encoding="utf-8").write(t)
    print("scan_universal_statement added to the site list")
