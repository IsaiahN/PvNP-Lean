import os, subprocess, sys
sys.stdout.reconfigure(encoding="utf-8")

ROOT = r"C:\Users\Admin\Desktop\decode\LeanReceipts"
BUILDLIB = os.path.join(ROOT, ".lake", "build", "lib", "lean", "LeanReceipts")
LOGDIR = r"C:\Users\Admin\AppData\Local\Temp\opencode"

# 1. clear stale logs: a log for a module whose olean does not exist and
#    whose lean is dead = a dead in-flight marker (skip-forever hazard)
for fn in os.listdir(LOGDIR):
    if fn.startswith("v4c_B5QFix") and fn.endswith(".log"):
        mod = fn[4:-4]
        if not os.path.exists(os.path.join(BUILDLIB, mod + ".olean")):
            try:
                os.remove(os.path.join(LOGDIR, fn))
                print("stale log removed:", fn)
            except FileNotFoundError:
                pass  # a concurrent dispatcher already cleaned it

# 2. dispatch: compile this shell's list, skip anything landed
for mod in sys.argv[1:]:
    ol = os.path.join(BUILDLIB, mod + ".olean")
    lg = os.path.join(LOGDIR, "v4c_" + mod + ".log")
    if os.path.exists(ol):
        print(mod, ": skip (olean)")
        continue
    with open(lg, "w") as f:
        r = subprocess.run(
            ["lake", "+leanprover/lean4:v4.36.0", "build", "LeanReceipts." + mod],
            cwd=ROOT, stdout=f, stderr=subprocess.STDOUT)
    ok = os.path.exists(ol)
    print(mod, ": exit", r.returncode, "olean", ok)
