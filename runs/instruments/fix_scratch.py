from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
s = s.replace('| succ w =>', '| succ w ih =>')
s = s.replace('      intro w_ih\n', '')
s = s.replace('have ex := w_ih hrest',
              'obtain \u27e8m2, hm2\u27e9 := ih hrest')
s = s.replace("hm'", 'hm2')
s = s.replace("m'", 'm2')
p.write_text(s, encoding='utf-8')
print('patched ok')
