from pathlib import Path
src = Path('gen_rung2_v6.py').read_text(encoding='utf-8')
src = src.replace('print("Rung2.lean generated (3 lemmas, the cases-first flatten-and-project trees)")emit(', 'print("Rung2.lean generated")\nemit(')
Path('gen_rung2_v6.py').write_text(src, encoding='utf-8')
print('fixed')
