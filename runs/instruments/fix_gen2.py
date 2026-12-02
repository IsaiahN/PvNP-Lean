from pathlib import Path
src = Path('gen_rung2_v4.py').read_text(encoding='utf-8')
if 'from pathlib import Path' not in src:
    lines = src.split('\n')
    # insert after the docstring comment
    for i, line in enumerate(lines):
        if line.startswith('def lit_lean'):
            lines.insert(i, 'from pathlib import Path\n')
            break
    src = '\n'.join(lines)
Path('gen_rung2_v4.py').write_text(src, encoding='utf-8')
print('Path import ensured')
