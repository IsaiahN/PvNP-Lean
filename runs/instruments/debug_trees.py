import sys
sys.stdout.reconfigure(encoding='utf-8')
src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())
for x in ['01000000', '10000000', '10100100', '11100010', '00000000']:
    t = parse_prefix(x)
    print(x, '->', repr(t)[:140])
