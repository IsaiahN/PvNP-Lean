import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\validation_package.html"
t = open(p, encoding="utf-8").read()
vals = {
    "restSigOk6s2_true": "propext, Quot.sound",
    "F6s2_err_true": "propext, Quot.sound",
    "F6s2_sound_true": "propext, Quot.sound",
    "F6s3_err_true": "propext, Quot.sound",
    "F6s3_sound_true": "propext, Quot.sound",
    "F6s3_valid": "propext, Quot.sound",
    "resist6s2_l2_exhibited": "propext, Classical.choice, Quot.sound",
}
n = 0
for name, ax in vals.items():
    i = t.find(name)
    if i < 0:
        print(name, ": not found")
        continue
    j = t.find('<td class="slot">[SLOT', i)
    if j < 0:
        print(name, ": no slot cell after (may be filled)")
        continue
    k = t.find("</td>", j)
    t = t[:j] + "<td>" + ax + " (measured, ProbeAxioms exit 0)</td>" + t[k + 5:]
    n += 1
print("axiom slots filled:", n)
open(p, "w", encoding="utf-8", newline="\n").write(t)
