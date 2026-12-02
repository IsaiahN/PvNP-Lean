from pathlib import Path
src = Path('gen_rung2_v6.py').read_text(encoding='utf-8')
# move the emit/rec defs BEFORE the emit-calls: find the def emit block start
i_def = src.find('def emit(name')
i_call = src.find('emit("geo_a_nf"')
defs_block = src[i_def:i_call]
rest = src[:i_def] + src[i_call:]
src = defs_block + rest
Path('gen_rung2_v6.py').write_text(src, encoding='utf-8')
print('defs moved before calls')
