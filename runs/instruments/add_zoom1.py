from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

anchor = '<div class="panel">\n  <h2>1 \u00b7 The nested spine (proved inclusions, proved strict separations marked)</h2>'
assert anchor in s, 'anchor not found'

panel = """<div class="panel">
  <h2>ZOOM 1 \u00b7 the three borders the ledger leaves open</h2>
  <p class="sub">Everything here is drawn from the 23-row relation ledger. Solid = proved. Dashed = open. Zoom is held at level 1: only P, NP, coNP and PSPACE. No deeper subclasses, no conditional arrows on the picture.</p>
  <svg viewBox="0 0 900 400" role="img" aria-label="zoom 1 Venn of P NP coNP inside PSPACE">
    <rect x="30" y="25" width="840" height="330" rx="16" fill="none" stroke="#6a6a8a" stroke-width="1.6"/>
    <text x="50" y="48" font-family="system-ui,sans-serif" font-size="12" fill="#dff1ff">PSPACE  (NP \u2286 PSPACE proved; PH \u2286 PSPACE proved)</text>
    <ellipse cx="360" cy="215" rx="215" ry="128" fill="none" stroke="#4fd18b" stroke-width="1.8"/>
    <ellipse cx="540" cy="215" rx="215" ry="128" fill="none" stroke="#6cc6ff" stroke-width="1.8"/>
    <text x="250" y="108" font-family="system-ui,sans-serif" font-size="13" fill="#d6ffe6">NP</text>
    <text x="612" y="108" font-family="system-ui,sans-serif" font-size="13" fill="#dff1ff">coNP</text>
    <ellipse cx="450" cy="215" rx="96" ry="60" fill="none" stroke="#d8a23a" stroke-width="2"/>
    <text x="450" y="212" text-anchor="middle" font-family="system-ui,sans-serif" font-size="13" fill="#ffe9bd">P</text>
    <text x="450" y="230" text-anchor="middle" font-family="system-ui,sans-serif" font-size="10" fill="#c8ae7a">FACTORING here too</text>
    <g font-family="system-ui,sans-serif" font-size="11" fill="#ffb0b0">
      <text x="120" y="300">1. NP \u2286 P ?  dashed border</text>
      <text x="120" y="318">2. coNP \u2286 P ?  dashed border</text>
      <text x="120" y="336">3. NP = coNP ?  lens not decidable</text>
    </g>
    <g stroke="#ffb0b0" stroke-width="1.4" stroke-dasharray="6 5" fill="none">
      <path d="M 355 153 A 96 60 0 0 0 355 277"/>
      <path d="M 545 153 A 96 60 0 0 1 545 277"/>
    </g>
  </svg>
  <table>
    <thead><tr><th>zoom-1 question</th><th>what coverage fixes</th><th>what it cannot fix</th></tr></thead>
    <tbody>
      <tr><td>P \u2286 NP</td><td class="proved">proved: P \u2286 NP; P \u2229 NP = P</td><td>the reverse inclusion NP \u2286 P is open</td></tr>
      <tr><td>P \u2286 coNP</td><td class="proved">proved: P closed under complement</td><td>the reverse inclusion coNP \u2286 P is open</td></tr>
      <tr><td>NP = coNP</td><td class="proved">FACTORING \u2208 NP \u2229 coNP (not NP-complete unless NP=coNP)</td><td>no certified language in NP \ coNP or coNP \ NP</td></tr>
      <tr><td>NP \u2286 P/poly</td><td class="cond">Karp-Lipton: would collapse PH to \u03a3\u2082</td><td>premise unproved; collapse is conditional only</td></tr>
      <tr><td>312 opened closures</td><td class="proved">all returned constructs_set_A = false, no crossing</td><td>search that finds nothing is never a proof of absence</td></tr>
    </tbody>
  </table>
  <div class="legend">Coverage fixes the whole spine and both proved inclusions. It leaves exactly three borders open. "Lack of" means no witness was found in 312 closures; the ledger itself records those four premises as uncut. Fig 8 :39 \u2014 "So a search that finds nothing is never a proof of absence." Fig 9 :60 \u2014 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."</div>
</div>

"""

s = s.replace(anchor, panel + anchor, 1)
p.write_text(s, encoding='utf-8')
print('zoom-1 panel inserted')
