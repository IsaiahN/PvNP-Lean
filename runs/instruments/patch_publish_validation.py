import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\publish_repo.py"
t = open(p, encoding="utf-8", errors="replace").read()
old = "site_files = ['kernel_lessons.html',"
new = "site_files = ['kernel_lessons.html', 'validation_package.html',"
assert old in t, "anchor miss"
t = t.replace(old, new, 1)
open(p, "w", encoding="utf-8").write(t)
print("validation_package.html added to the site_files list")
