import os, subprocess, sys
sys.stdout.reconfigure(encoding="utf-8")

ROOT = r"C:\Users\Admin\Desktop\decode\LeanReceipts"
BUILDLIB = os.path.join(ROOT, ".lake", "build", "lib", "lean", "LeanReceipts")
LOGDIR = r"C:\Users\Admin\AppData\Local\Temp\opencode"

# NOTE: no stale-log cleanup here - an in-flight compile holds its log
# open and a concurrent delete crashes. The skip rule is olean-only:
# landed -> skip; else compile (the log is opened fresh with 'w').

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
