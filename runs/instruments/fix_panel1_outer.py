from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

h2 = '<h2>1 · The nested spine (proved inclusions, proved strict separations marked)</h2>'
h2i = s.index(h2)
panel_start = s.rindex('<div class="panel">', 0, h2i)
panel_end = s.index('<div class="panel">', h2i)
close = s.rindex('</div>', 0, panel_end)

new = '''<div class="panel">
  <h2>1 · The nested spine — outer structure (interior opened in ZOOM 2)</h2>
  <p class="sub">The seals are the boundaries; the rungs between two seals are one stratum with one ground. <b>Teal = certified seal</b> (one G per stratum); <b>blue dashed = time rung</b> (no seal); <b>amber dashed = suspected boundary</b>. Everything inside the PSPACE seal is removed here because ZOOM 2 opens it in full detail.</p>
  <div style="display:flex;gap:14px;align-items:flex-start;flex-wrap:wrap">
    <svg viewBox="0 0 900 420" role="img" aria-label="outer nested spine down to PSPACE seal" style="flex:2 1 560px;min-width:0">
      <g fill="none" stroke-linejoin="round">
        <ellipse cx="450" cy="210" rx="415" ry="200" stroke="#4fd18b" stroke-width="3"/>
        <ellipse cx="450" cy="210" rx="355" ry="168" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="7 5"/>
        <ellipse cx="450" cy="210" rx="300" ry="138" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="7 5"/>
        <ellipse cx="450" cy="210" rx="248" ry="112" stroke="#4fd18b" stroke-width="3"/>
      </g>
      <g font-family="system-ui,sans-serif" font-size="12" fill="#dff1ff" text-anchor="middle">
        <text x="450" y="30" fill="#9fffc0">EXPSPACE = NEXPSPACE — SEALED</text>
        <text x="450" y="70" fill="#9fd8ff">NEXP — time rung, no seal</text>
        <text x="450" y="108" fill="#9fd8ff">EXP — time rung, no seal</text>
        <text x="450" y="146" fill="#9fffc0">PSPACE = NPSPACE — SEALED (Savitch 1970)</text>
      </g>
      <g font-family="system-ui,sans-serif" font-size="10.5" fill="#93a7bd" text-anchor="middle">
        <text x="450" y="196">INTERIOR REMOVED — OPENED IN ZOOM 2</text>
        <text x="450" y="216">NP, P, NL, L  ·  polyL, log³, log²</text>
        <text x="450" y="236" fill="#ffe9bd">suspected L = NL boundary and its G? live in ZOOM 2</text>
      </g>
      <g font-family="system-ui,sans-serif" font-size="11" fill="#c0b0ea">
        <circle cx="855" cy="210" r="11" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="855" y="214" text-anchor="middle">G</text>
        <circle cx="698" cy="210" r="11" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="698" y="214" text-anchor="middle">G</text>
      </g>
    </svg>
    <div style="flex:1 1 240px;min-width:210px;font-size:11px;line-height:1.5;color:#93a7bd;background:#0b1320;border:1px solid #27405e;border-radius:8px;padding:10px 12px">
      <div style="color:#9fd8ff;font-weight:600;margin-bottom:6px">SIDE NOTES</div>
      <div style="color:#ffb0b0">P ⊊ EXP — time hierarchy.</div>
      <div style="color:#ffb0b0">L ⊊ PSPACE — space hierarchy.</div>
      <div style="color:#ffb0b0">PSPACE ⊊ EXPSPACE — space hierarchy.</div>
      <div style="color:#ffb0b0">NP ⊊ NEXPTIME — time hierarchy.</div>
      <div style="color:#d8a23a">At least one of P⊊NP, NP⊊PSPACE, PSPACE⊊EXP is strict — which is open.</div>
      <div style="color:#d8a23a">At least one of L⊊NL, NL⊊P, P⊊NP, NP⊊PSPACE is strict — which is open.</div>
      <div style="margin-top:8px;color:#9fffc0">STRATUM A — one ground: NEXP, EXP between the EXPSPACE and PSPACE seals.</div>
      <div style="color:#c0b0ea">G = one GM + Ground per stratum, on the seal. Rungs have no G.</div>
    </div>
  </div>
  <div class="legend">L⊆NL⊆P⊆NP⊆PSPACE⊆EXP⊆NEXP⊆EXPSPACE is proved. The teal ellipses are the certified seals. The interior of PSPACE is intentionally omitted here — it is drawn at full resolution in ZOOM 2 (panel 1b), including NP, P, NL, L, polyL, log³, log² and the suspected L=NL boundary. Above EXPSPACE infinitely many further seals exist (2EXPSPACE=N2EXPSPACE, …) — Fig 4 :33-34 "there is no top." No P=NP or P≠NP claim.</div>
</div>'''

s = s[:panel_start] + new + s[close + len('</div>'):]
p.write_text(s, encoding='utf-8')
print('panel 1 rebuilt as outer structure')
