import sys
data = open(r'C:\Users\Admin\Desktop\decode\liftchain_probe4.log', 'rb').read()
text = data.decode('utf-16') if data[:2] in (b'\xff\xfe', b'\xfe\xff') else data.decode('utf-8', errors='replace')
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
lines = text.splitlines()
errlines = [l for l in lines if 'error' in l.lower()]
print('ERROR COUNT:', len(errlines))
for l in errlines[:15]:
    print(l)
print('---TAIL---')
print('\n'.join(lines[-8:]))
