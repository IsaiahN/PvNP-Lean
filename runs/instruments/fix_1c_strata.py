from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

start = s.index('  <svg viewBox="0 0 900 520" role="img" aria-label="strata bands between seals">')
end = s.index('  </svg>', start) + len('  </svg>')

new = '''  <svg viewBox="0 0 900 540" role="img" aria-label="strata bands between seals">
    <g font-family="system-ui,sans-serif">
      <rect x="40" y="20" width="820" height="130" rx="12" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="60" y="42" font-size="12" fill="#9fffc0">STRATUM A — ground: EXPSPACE = NEXPSPACE  ·  SEALED</text>
      <circle cx="806" cy="40" r="11" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="806" y="44" text-anchor="middle" font-size="11" fill="#9fffc0">G</text>
      <rect x="70" y="58" width="300" height="32" rx="6" fill="#0e1726" stroke="#6a6a8a"/>
      <text x="82" y="80" font-size="11" fill="#dff1ff">NEXP  (time rung — no seal)</text>
      <rect x="70" y="100" width="300" height="32" rx="6" fill="#0e1726" stroke="#6a6a8a"/>
      <text x="82" y="122" font-size="11" fill="#dff1ff">EXP  (time rung — no seal)</text>
      <text x="420" y="82" font-size="10.5" fill="#93a7bd">one ground for both rungs</text>
      <text x="420" y="106" font-size="10.5" fill="#93a7bd">rungs are seats, not strata</text>

      <rect x="40" y="162" width="820" height="228" rx="12" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="60" y="184" font-size="12" fill="#9fffc0">STRATUM B — ground: PSPACE = NPSPACE  ·  SEALED (Savitch 1970)</text>
      <circle cx="806" cy="182" r="11" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="806" y="186" text-anchor="middle" font-size="11" fill="#9fffc0">G</text>
      <g font-size="10.5" fill="#dff1ff">
        <rect x="70" y="202" width="150" height="28" rx="5" fill="#0e1726" stroke="#6a6a8a"/><text x="80" y="221">PH</text>
        <rect x="232" y="202" width="150" height="28" rx="5" fill="#0e1726" stroke="#6a6a8a"/><text x="242" y="221">NP</text>
        <rect x="394" y="202" width="150" height="28" rx="5" fill="#0e1726" stroke="#6a6a8a"/><text x="404" y="221">P</text>
        <rect x="70" y="240" width="170" height="28" rx="5" fill="#0e1726" stroke="#8a8aaa"/><text x="80" y="259">polyL</text>
        <rect x="252" y="240" width="170" height="28" rx="5" fill="#0e1726" stroke="#8a8aaa"/><text x="262" y="259">DSPACE(log³ n)</text>
        <rect x="434" y="240" width="170" height="28" rx="5" fill="#0e1726" stroke="#8a8aaa"/><text x="444" y="259">DSPACE(log² n)</text>
      </g>
      <text x="630" y="222" font-size="10" fill="#93a7bd">PH, NP, P = time rungs</text>
      <text x="630" y="260" font-size="10" fill="#93a7bd">polyL, log³, log² = space rungs</text>
      <text x="70" y="292" font-size="10.5" fill="#93a7bd">ALL six sit inside the PSPACE seal — one ground, no seal among them</text>
      <text x="70" y="316" font-size="10.5" fill="#9fd8ff">Savitch lands in DSPACE(log² n) — the gap stays inside stratum B</text>
      <text x="70" y="340" font-size="10.5" fill="#9fd8ff">zoom 2 (1b) draws exactly these rungs nested inside PSPACE = NPSPACE</text>
      <text x="70" y="370" font-size="10.5" fill="#c0b0ea">Savitch's seal is the atom handed down from Stratum A</text>

      <rect x="40" y="402" width="820" height="120" rx="12" fill="#1a160e" stroke="#d8a23a" stroke-width="2.5" stroke-dasharray="9 6"/>
      <text x="60" y="424" font-size="12" fill="#ffe9bd">STRATUM C — suspected ground: L = NL ?  ·  NOT CERTIFIED (open)</text>
      <circle cx="806" cy="422" r="11" fill="#0e1726" stroke="#d8a23a" stroke-width="2"/><text x="806" y="426" text-anchor="middle" font-size="11" fill="#ffe9bd">G?</text>
      <g font-size="10.5" fill="#dff1ff">
        <rect x="70" y="442" width="170" height="28" rx="5" fill="#0e1726" stroke="#d8a23a" stroke-dasharray="5 3"/><text x="80" y="461">NL = NSPACE(log n)</text>
        <rect x="252" y="442" width="170" height="28" rx="5" fill="#0e1726" stroke="#6cc6ff"/><text x="262" y="461">L = DSPACE(log n)</text>
      </g>
      <text x="450" y="461" font-size="10.5" fill="#ffb0b0">the suspected boundary pair — if they seal, C closes</text>
      <text x="60" y="498" font-size="10.5" fill="#ffb0b0">Fig 6 :27 — depth and genuine absence look the same from inside the frame. Dashed = filter, not a verdict.</text>

      <g stroke="#4fd18b" stroke-width="1.6" fill="none">
        <path d="M 450 150 L 450 162"/><path d="M 444 156 L 450 162 L 456 156"/>
        <path d="M 450 390 L 450 402"/><path d="M 444 396 L 450 402 L 456 396"/>
      </g>
      <text x="470" y="158" font-size="10" fill="#9fffc0">settled seal becomes atom for next stratum</text>
      <text x="470" y="398" font-size="10" fill="#ffe9bd">suspected boundary — recursion continues but seal unproved</text>
    </g>
  </svg>'''
s = s[:start] + new + s[end:]
p.write_text(s, encoding='utf-8')
print('1c rebuilt')
