import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("rung_npar.py")
s = p.read_text(encoding="utf-8")

# FIX 1 (line 63): the hardcoded banner -> the honest N
s = s.replace('print("SAT_14: ON", int(Tarr.sum()), "OFF", N_IN - int(Tarr.sum()), flush=True)',
              'print(f"SAT_{N}: ON {int(Tarr.sum())} OFF {N_IN - int(Tarr.sum())}", flush=True)')

# FIX 2 (line 369): the malformed f-string hack -> the honest vector-build banner
old_vb = '''    print(f"VECTOR BUILD n=%d: % (n,) if False else 'VECTOR BUILD n=14:' {N_PAT:,} patterns'''
assert old_vb in s, "the malformed banner not found"
s = s.replace("VECTOR BUILD n=%d: % (n,) if False else 'VECTOR BUILD n=14:' {N_PAT:,}",
              f"VECTOR BUILD n={{N}}: {{N_PAT:,}}")

# FIX 3 (lines 386-387): THE CHILD-SPAWN BUG - the children ran with the default
# NPAR=14 (the n=16 probe computed n=14 rungs). The spawn passes W=1 + NPAR:
old_spawn = """                p = subprocess.Popen([_sys.executable, os.path.abspath(_sys.argv[0]),
                                      str(k), str(k + 1)], env=env)"""
new_spawn = """                # THE RUN-322 FIX: the children MUST receive NPAR (they defaulted
                # to 14 - the n=16 probe's launch computed n=14 rungs silently).
                p = subprocess.Popen([_sys.executable, os.path.abspath(_sys.argv[0]),
                                      str(k), str(k + 1), '1', str(NPAR)], env=env)"""
assert s.count(old_spawn) == 1, f"spawn found {s.count(old_spawn)} times"
s = s.replace(old_spawn, new_spawn)

p.write_text(s, encoding="utf-8")
print("rung_npar.py patched: banner N-honest, vector-build banner fixed,")
print("child-spawn passes NPAR (the n=16 parameterization now reaches the rungs)")
