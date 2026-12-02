import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('convert_docs.py')
s = p.read_text(encoding='utf-8')

# 1. the table-buffer + flush_table, inserted before the loop
loop_anchor = "    for raw in md.split('\\n'):"
assert loop_anchor in s, 'loop anchor'
flush = """    table_rows = []
    def flush_table():
        if not table_rows:
            return
        head = table_rows[0]
        thead = '<thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in head) + '</tr></thead>'
        tbody = ''.join('<tr>' + ''.join(f'<td>{inline(c)}</td>' for c in r) + '</tr>'
                        for r in table_rows[1:])
        out.append('<table>' + thead + '<tbody>' + tbody + '</tbody></table>')
        table_rows.clear()
"""
s = s.replace(loop_anchor, flush + loop_anchor, 1)

# 2. the top-of-loop flush after s = raw.rstrip()
s_anchor = "        s = raw.rstrip()\n"
assert s_anchor in s, 'rstrip anchor'
s = s.replace(s_anchor,
              s_anchor + "        if not (s.strip().startswith('|') and '|' in s.strip()[1:]):\n"
                         "            flush_table()\n", 1)

# 3. the table-branch: buffer instead of emit-per-row
old_t = """        if s.strip().startswith('|') and '|' in s.strip()[1:]:
            close_lists()
            cells = [c.strip() for c in s.strip().strip('|').split('|')]
            if all(re.fullmatch(r':?-{2,}:?', c) for c in cells):
                continue
            if not out or '<tr>' not in out[-1] and '</thead>' not in out[-3 if len(out) >= 3 else -1:]:
                pass
            out.append('<table><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in cells) + '</tr></table>')
            continue"""
new_t = """        if s.strip().startswith('|') and '|' in s.strip()[1:]:
            cells = [c.strip() for c in s.strip().strip('|').split('|')]
            if all(re.fullmatch(r':?-{2,}:?', c) for c in cells):
                continue
            if not table_rows:
                close_lists()
            table_rows.append(cells)
            continue"""
assert old_t in s, 'table branch anchor'
s = s.replace(old_t, new_t)

# 4. the final flush before the return
old_ret = "    close_lists()\n    return '\\n'.join(out)"
new_ret = "    flush_table()\n    close_lists()\n    return '\\n'.join(out)"
assert old_ret in s, 'return anchor'
s = s.replace(old_ret, new_ret)

p.write_text(s, encoding='utf-8')
print('convert_docs: one-table buffering in')

# 5. the th/td cell styling
c = Path('pvnp.css').read_text(encoding='utf-8')
if '.pvnp-doc th' not in c:
    i = c.find('.pvnp-doc table {')
    assert i != -1
    j = c.find('\n', i)
    cell = ("\n.pvnp-doc th, .pvnp-doc td { border: 1px solid var(--border); padding: 7px 10px; "
            "text-align: left; vertical-align: top; }\n"
            ".pvnp-doc th { color: var(--text-muted); text-transform: uppercase; "
            "letter-spacing: 0.05em; font-size: 0.64rem; white-space: nowrap; }\n"
            ".pvnp-doc tbody tr:nth-child(odd) td { background: rgba(255,255,255,0.015); }\n")
    c = c[:j + 1] + cell + c[j + 1:]
    Path('pvnp.css').write_text(c, encoding='utf-8')
    print('th/td cell styling added')
else:
    print('th/td styling already present')
