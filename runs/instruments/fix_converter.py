from pathlib import Path

p = Path('convert_docs.py')
s = p.read_text(encoding='utf-8')
old = """def md_to_html(md):
    out, in_code, code_buf, list_stack = [], False, [], []
    def close_lists():
        while list_stack:
            out.append('</' + list_stack.pop() + '>')
    for raw in md.split('\\n'):
        if raw.strip().startswith('```'):
            if in_code:
                out.append('<pre><code>' + H.escape('\\n'.join(code_buf)) + '</code></pre>')
                code_buf, in_code = [], False
            else:
                close_lists(); in_code = True
            continue
        if in_code:
            code_buf.append(raw); continue
        s = raw.rstrip()
        if not s.strip():
            close_lists(); continue"""
new = """def md_to_html(md):
    out, in_code, code_buf, list_stack = [], False, [], []
    para = []
    def flush_para():
        if para:
            out.append('<p>' + inline(' '.join(para)) + '</p>')
            para.clear()
    def close_lists():
        while list_stack:
            out.append('</' + list_stack.pop() + '>')
    for raw in md.split('\\n'):
        if raw.strip().startswith('```'):
            flush_para()
            if in_code:
                out.append('<pre><code>' + H.escape('\\n'.join(code_buf)) + '</code></pre>')
                code_buf, in_code = [], False
            else:
                close_lists(); in_code = True
            continue
        if in_code:
            code_buf.append(raw); continue
        s = raw.rstrip()
        if not s.strip():
            flush_para(); close_lists(); continue"""
assert old in s, 'md_to_html head anchor'
s = s.replace(old, new)

# the special-cases: flush the para first
old2 = """        if s.startswith('---') and set(s.strip()) <= {'-'}:
            close_lists(); out.append('<hr>'); continue
        m = re.match(r'^(#{1,4})\\s+(.*)', s)
        if m:
            close_lists()"""
new2 = """        if s.startswith('---') and set(s.strip()) <= {'-'}:
            flush_para(); close_lists(); out.append('<hr>'); continue
        m = re.match(r'^(#{1,4})\\s+(.*)', s)
        if m:
            flush_para(); close_lists()"""
assert old2 in s, 'special anchor'
s = s.replace(old2, new2)

old3 = """        if s.strip().startswith('>'):
            close_lists(); out.append('<blockquote>'"""
new3 = """        if s.strip().startswith('>'):
            flush_para(); close_lists(); out.append('<blockquote>'"""
assert old3 in s, 'quote anchor'
s = s.replace(old3, new3)

old4 = """        m = re.match(r'^\\s*-\\s+(.*)', s)
        if m:
            close_lists();"""
new4 = """        m = re.match(r'^\\s*-\\s+(.*)', s)
        if m:
            flush_para(); close_lists();"""
assert old4 in s, 'ul anchor'
s = s.replace(old4, new4)

old5 = """        m = re.match(r'^\\s*\\d+\\.\\s+(.*)', s)
        if m:
            close_lists();"""
new5 = """        m = re.match(r'^\\s*\\d+\\.\\s+(.*)', s)
        if m:
            flush_para(); close_lists();"""
assert old5 in s, 'ol anchor'
s = s.replace(old5, new5)

old6 = """        if s.strip().startswith('|') and '|' in s.strip()[1:]:
            close_lists()"""
new6 = """        if s.strip().startswith('|') and '|' in s.strip()[1:]:
            flush_para(); close_lists()"""
assert old6 in s, 'table anchor'
s = s.replace(old6, new6)

old7 = """        close_lists()
        out.append('<p>' + inline(s) + '</p>')
    close_lists()
    return '\\n'.join(out)"""
new7 = """        flush_para(); close_lists()
        para.append(s.strip())
    flush_para(); close_lists()
    return '\\n'.join(out)"""
assert old7 in s, 'plain anchor'
s = s.replace(old7, new7)

p.write_text(s, encoding='utf-8')
print('converter: paragraph-merging added')
