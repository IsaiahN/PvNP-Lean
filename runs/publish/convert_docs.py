"""Convert the record/census/notice/guide documents to themed HTML pages (nav + pvnp.css),
plus the hub index. Line-based markdown: headers, bullets, code fences, inline code, bold,
links, hr, blockquotes, tables. HTML-escaped first."""
import re
import html as H
from pathlib import Path
from inject_nav import sidebar as nav_sidebar

def nav(active):
    return nav_sidebar(active)

TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet">
<link rel="stylesheet" href="assets/pvnp.css">
</head>
<body>
{nav}
<main class="pvnp-doc">
{body}
</main>
<footer class="pvnp-statusbar"><span class="dot"></span><span>PvNP Lean - the receipt layer of the tether record - no P vs NP claim without a ground-certified receipt</span></footer>
</body>
</html>
"""

def inline(t):
    t = t.replace('\u2014', ' - ').replace('\u2013', ' - ')
    t = H.escape(t, quote=False)
    t = re.sub(r'`([^`]+)`', r'<code>\1</code>', t)
    t = re.sub(r'\*\*([^*]+)\*\*', r'<strong>\1</strong>', t)
    t = re.sub(r'\[([^\]]+)\]\(([^)]+)\)', r'<a href="\2">\1</a>', t)
    return t

def md_to_html(md):
    out, in_code, code_buf, list_stack = [], False, [], []
    def close_lists():
        while list_stack:
            out.append('</' + list_stack.pop() + '>')
    table_rows = []
    def flush_table():
        if not table_rows:
            return
        head = table_rows[0]
        thead = '<thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in head) + '</tr></thead>'
        tbody = ''.join('<tr>' + ''.join(f'<td>{inline(c)}</td>' for c in r) + '</tr>'
                        for r in table_rows[1:])
        out.append('<table>' + thead + '<tbody>' + tbody + '</tbody></table>')
        table_rows.clear()
    for raw in md.split('\n'):
        if raw.strip().startswith('```'):
            if in_code:
                out.append('<pre><code>' + H.escape('\n'.join(code_buf)) + '</code></pre>')
                code_buf, in_code = [], False
            else:
                close_lists(); in_code = True
            continue
        if in_code:
            code_buf.append(raw); continue
        s = raw.rstrip()
        if not (s.strip().startswith('|') and '|' in s.strip()[1:]):
            flush_table()
        if not s.strip():
            close_lists(); continue
        if s.startswith('---') and set(s.strip()) <= {'-'}:
            close_lists(); out.append('<hr>'); continue
        m = re.match(r'^(#{1,4})\s+(.*)', s)
        if m:
            close_lists()
            lvl = min(len(m.group(1)) + 1, 4)
            out.append(f'<h{lvl}>{inline(m.group(2))}</h{lvl}>')
            continue
        if s.strip().startswith('>'):
            close_lists(); out.append('<blockquote>' + inline(s.strip().lstrip('> ').rstrip()) + '</blockquote>')
            continue
        m = re.match(r'^\s*-\s+(.*)', s)
        if m:
            if not list_stack or list_stack[-1] != 'ul':
                close_lists(); out.append('<ul>'); list_stack.append('ul')
            out.append('<li>' + inline(m.group(1)) + '</li>')
            continue
        m = re.match(r'^\s*\d+\.\s+(.*)', s)
        if m:
            if not list_stack or list_stack[-1] != 'ol':
                close_lists(); out.append('<ol>'); list_stack.append('ol')
            out.append('<li>' + inline(m.group(1)) + '</li>')
            continue
        if s.strip().startswith('|') and '|' in s.strip()[1:]:
            cells = [c.strip() for c in s.strip().strip('|').split('|')]
            if all(re.fullmatch(r':?-{2,}:?', c) for c in cells):
                continue
            if not table_rows:
                close_lists()
            table_rows.append(cells)
            continue
        close_lists()
        out.append('<p>' + inline(s) + '</p>')
    flush_table()
    close_lists()
    return '\n'.join(out)

def page(src_md, title, out_name, active):
    md = Path(src_md).read_text(encoding='utf-8', errors='replace')
    body = md_to_html(md)
    # every doc-page gets a uniform h1 (the h1 + the rule underneath), with the
    # md's own first heading demoted if it duplicates the title
    display = title.split(' - ')[0] if ' - ' in title else title
    body = '<h1>' + inline(display) + '</h1>\n' + body
    Path(out_name).write_text(
        TEMPLATE.format(title=title, nav=nav(active), body=body),
        encoding='utf-8')
    print(out_name, 'written')

if __name__ == '__main__':
    page('TETHER_VPVNP_TRANSFER_RECORD.md', 'The Derivation Record - PvNP Lean', 'record.html', 'record')
    page('THEOREM_CLASS_CENSUS.md', 'The Theorem Class Census - PvNP Lean', 'census.html', 'census')
    page('LeanReceipts/README.md', 'The Lean Receipts - PvNP Lean', 'receipts.html', 'receipts')
    page('reverser_flag_notice.md', 'Reversers and Flag Discipline - PvNP Lean', 'reversers.html', 'rev')
    page('WHY.md', 'Why This Program Exists - PvNP Lean', 'why.html', 'why')
    # RUN 428: the session's new paper-forms as pages (the corrected-chain consolidation +
    # the three session paper-forms). The Lean blocks live as lean/ source in the repo;
    # the hub cards link them by their GitHub blob paths.
    page('record/data/corrected_chain_paper_form.md', 'The Corrected Invariant Chain - PvNP Lean', 'corrected_chain.html', 'corrected_chain')
    page('record/data/trackinvc_step_paper_form.md', 'The TrackInvC Step Argument - PvNP Lean', 'trackinvc_step.html', 'trackinvc_step')
    page('record/data/bridge_circuit_substrate_paper_form.md', 'The Circuit Substrate Bridge - PvNP Lean', 'bridge_circuit_substrate.html', 'bridge_circuit_substrate')
    page('record/data/bridge_br3_ac0_rung_paper_form.md', 'The BR3 AC0 Rung Pricing - PvNP Lean', 'bridge_br3_ac0_rung.html', 'bridge_br3_ac0_rung')
    # RUN 456: the refresh pass. The B6 paper-form (BR3-c/BR3-d, the pricing after
    # BR3-b's landing) was the one new paper-form not yet paged.
    page('record/data/bridge_br3cd_pricing_paper_form.md', 'The BR3-c/d Pricing - PvNP Lean', 'bridge_br3cd_pricing.html', 'bridge_br3cd_pricing')
    # RUN 473: the Docs-3 refresh pass. The B6/S3 paper-form (the crossing's map: the
    # class gap, the three routes, the barriers sharpened, the S3-D1/D2/D3 ladder).
    page('record/data/bridge_s3_pricing_paper_form.md', 'The S3 Pricing - PvNP Lean', 'bridge_s3_pricing.html', 'bridge_s3_pricing')
    # RUN 495: the Docs-4 refresh pass. The B6/S3-D3 paper-form (the cut/topology side's
    # pricing: per DAGSWEEP the sharing's power is topological, not functional - the
    # wiring/reachability side condition priced, the budgeted sizes, the composed measure).
    page('record/data/bridge_s3d3_cut_topology_paper_form.md', 'The Cut/Topology Pricing - PvNP Lean', 'bridge_s3d3_cut_topology.html', 'bridge_s3d3_cut_topology')
