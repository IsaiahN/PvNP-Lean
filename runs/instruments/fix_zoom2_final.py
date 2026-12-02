from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

# Locate panel 1b (the panel containing the h2 for ZOOM 2) through its closing </div> before panel 1c
h2 = '<h2>1b · ZOOM 2 — the bottom of the spine, opened (what was missing)</h2>'
h2i = s.index(h2)
panel_start = s.rindex('<div class="panel">', 0, h2i)
panel_end = s.index('<div class="panel">', h2i)
# panel_end points at 1c's opening div; the 1b panel closes just before it
close = s.rindex('</div>', 0, panel_end)

new = '''<div class="panel">
  <h2>1b · ZOOM 2 — the bottom of the spine, opened (what was missing)</h2>
  <p class="sub">The old spine drew L directly inside PSPACE, hiding the log stack. The circles below are the rungs inside ONE stratum — seals bound strata, not rungs. <b>Blue dashed = time rungs (NP, P, NL)</b>; <b>grey = space rungs (polyL, log³, log²)</b>; <b>teal = certified seal</b>; <b>amber dashed = suspected boundary</b>. One G per stratum on its seal; rungs have no G. Radii across the two kinds assert no containment.</p>
  <div style="display:flex;gap:14px;align-items:flex-start;flex-wrap:wrap">
    <svg viewBox="0 0 900 500" role="img" aria-label="opened log space stack inside PSPACE" style="flex:2 1 560px;min-width:0">
      <g fill="none" stroke-linejoin="round">
        <ellipse cx="450" cy="245" rx="405" ry="212" stroke="#4fd18b" stroke-width="3"/>
        <ellipse cx="450" cy="245" rx="405" ry="212" stroke="#4fd18b" stroke-width="1" opacity="0.5" transform="translate(0,5)"/>
        <ellipse cx="450" cy="245" rx="320" ry="166" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="7 5"/>
        <ellipse cx="450" cy="245" rx="275" ry="143" stroke="#8a8aaa" stroke-width="1.4"/>
        <ellipse cx="450" cy="245" rx="235" ry="122" stroke="#9a9aba" stroke-width="1.4"/>
        <ellipse cx="450" cy="245" rx="200" ry="104" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="7 5"/>
        <ellipse cx="450" cy="245" rx="165" ry="86" stroke="#9a9aba" stroke-width="1.4"/>
        <ellipse cx="450" cy="245" rx="120" ry="60" stroke="#d8a23a" stroke-width="1.8" stroke-dasharray="7 5"/>
        <ellipse cx="450" cy="245" rx="62" ry="28" stroke="#6cc6ff" stroke-width="1.6"/>
      </g>
      <g font-family="system-ui,sans-serif" font-size="11" fill="#dff1ff" text-anchor="middle">
        <text x="450" y="44" fill="#9fffc0">PSPACE = NPSPACE — SEALED: STRATUM B, ONE GROUND</text>
        <text x="450" y="88" fill="#9fd8ff">NP — time rung</text>
        <text x="450" y="112">polyL = ∪ₖ DSPACE(logᵏ n)</text>
        <text x="450" y="136">DSPACE(log³ n)</text>
        <text x="450" y="156" fill="#9fd8ff">P — time rung</text>
        <text x="450" y="176" fill="#d8a23a">DSPACE(log² n) — Savitch lands here</text>
        <text x="450" y="200" fill="#ffb0b0">NL — NSPACE(log n) = DSPACE(log n) ?</text>
        <text x="450" y="232">L — DSPACE(log n)</text>
      </g>
      <g font-family="system-ui,sans-serif" font-size="11" fill="#c0b0ea">
        <circle cx="838" cy="290" r="10" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="838" y="294" text-anchor="middle">G</text>
        <circle cx="521" cy="290" r="10" fill="#0e1726" stroke="#d8a23a" stroke-width="2" stroke-dasharray="4 3"/><text x="521" y="294" text-anchor="middle" fill="#ffe9bd">G?</text>
      </g>
    </svg>
    <div style="flex:1 1 240px;min-width:210px;font-size:11px;line-height:1.5;color:#93a7bd;background:#0b1320;border:1px solid #27405e;border-radius:8px;padding:10px 12px">
      <div style="color:#9fd8ff;font-weight:600;margin-bottom:6px">SIDE NOTES</div>
      <div style="color:#ffb0b0">OPEN SEAM: L vs NL ? — directed reachability is NL-complete.</div>
      <div style="color:#ffb0b0">Savitch: NL ⊆ L² — log n → log² n lands inside B.</div>
      <div style="color:#9fffc0">SEALED: PSPACE = NPSPACE; EXPSPACE = NEXPSPACE.</div>
      <div style="color:#d8a23a">NL = coNL by complement (Immerman–Szelepcsényi).</div>
      <div style="color:#9fd8ff">Time chain inside PSPACE: L ⊆ NL ⊆ P ⊆ NP ⊆ PH — no seal.</div>
      <div style="color:#9fd8ff">P ⊊ EXP proved; EXP vs NEXP still open.</div>
      <div style="margin-top:8px;color:#ffe9bd">Within a chain containment is proved; across the two kinds it is not.</div>
    </div>
  </div>
  <div class="legend">The log stack is real and strictly increasing; polyL, log³ and log² all sit inside the PSPACE seal, so they belong to stratum B. These bands are rungs inside one ground, not strata. Savitch lands in log², still inside B. The dashed amber boundary L = NL is suspected, not certified. No P=NP or P≠NP claim: seals are on the space axis and the time axis stays open at every scale.</div>
</div>'''

s = s[:panel_start] + new + s[close + len('</div>'):]
p.write_text(s, encoding='utf-8')
print('zoom 2 rebuilt: circles + sidebar, TIME AXIS box removed')
