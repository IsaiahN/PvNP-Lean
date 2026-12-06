import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\publish_repo.py"
t = open(p, encoding="utf-8", errors="replace").read()
old = "site_files = ['index.html', 'problem_space_graph.html', 'p_np_venn.html', 'proto_instrument.html',"
new = ("site_files = ['kernel_lessons.html',\n"
       "              'index.html', 'problem_space_graph.html', 'p_np_venn.html', 'proto_instrument.html',")
assert old in t, "site_files anchor miss"
t = t.replace(old, new, 1)
open(p, "w", encoding="utf-8").write(t)
print("kernel_lessons.html added to the site_files list")
