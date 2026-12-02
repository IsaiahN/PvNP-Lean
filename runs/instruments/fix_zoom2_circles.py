from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

marker = '<svg viewBox="0 0 900 500" role="img" aria-label="opened log space stack inside PSPACE">'
start = s.index(marker)
end = s.index('  </svg>', start) + len('  </svg>')

new = '''<svg viewBox="0 0 900 500" role="img" aria-label="opened log space stack inside PSPACE">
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
      <text x="450" y="44" fill="#9fffc0">PSPACE = NPSPACE — SEALED (Savitch): STRATUM B, ONE GROUND</text>
      <text x="450" y="88" fill="#9fd8ff">NP (time rung — no seal)</text>
      <text x="450" y="112">polyL = ∪ₖ DSPACE(logᵏ n)</text>
      <text x="450" y="136">DSPACE(log³ n)</text>
      <text x="450" y="156" fill="#9fd8ff">P (time rung — no seal)</text>
      <text x="450" y="176" fill="#d8a23a">DSPACE(log² n) — Savitch lands here</text>
      <text x="450" y="200" fill="#ffb0b0">NL = NSPACE(log n) — is it DSPACE(log n) ?</text>
      <text x="450" y="232" fill="#dff1ff">L = DSPACE(log n)</text>
    </g>
    <g font-family="system-ui,sans-serif" font-size="10.5">
      <text x="60" y="300" fill="#ffb0b0">OPEN SEAM: L vs NL ?  (directed reachability is NL-complete)</text>
      <text x="60" y="318" fill="#ffb0b0">Savitch: NL ⊆ L² — log n → log² n lands in the NEXT unit</text>
      <text x="60" y="336" fill="#9fffc0">SEALED: PSPACE = NPSPACE; EXPSPACE = NEXPSPACE</text>
      <text x="60" y="354" fill="#d8a23a">NL = coNL sealed by complement (Immerman–Szelepcsényi)</text>
      <text x="60" y="372" fill="#9fd8ff">BLUE DASHED = time rungs (NP, P, NL); GREY = space rungs (polyL, log³, log²)</text>
      <text x="60" y="390" fill="#ffe9bd">Two chains share the page; radii across the two kinds assert NO containment.</text>
      <text x="60" y="408" fill="#9fd8ff">Within a chain containment is proved; across the chains it is not.</text>
    </g>
    <g font-family="system-ui,sans-serif" font-size="11" fill="#c0b0ea">
      <circle cx="838" cy="290" r="10" fill="#0e1726" stroke="#4fd18b" stroke-width="2"/><text x="838" y="294" text-anchor="middle">G</text>
      <circle cx="521" cy="290" r="10" fill="#0e1726" stroke="#d8a23a" stroke-width="2" stroke-dasharray="4 3"/><text x="521" y="294" text-anchor="middle" fill="#ffe9bd">G?</text>
    </g>
    <g font-family="system-ui,sans-serif">
      <rect x="756" y="48" width="136" height="118" rx="8" fill="#0e1726" stroke="#6cc6ff" stroke-width="1.2"/>
      <text x="824" y="66" text-anchor="middle" font-size="10" fill="#9fd8ff">TIME CHAIN — NO SEAL, NO G</text>
      <text x=772 y="92" font-size="11" fill="#dff1ff">NP</text>
      <text x="772" y="112" font-size="11" fill="#dff1ff">P</text>
      <text x="772" y="132" font-size="11" fill="#dff1ff">NL</text>
      <text x="772" y="152" font-size="11" fill="#dff1ff">L</text>
    </g>
  </svg>'''
new = new.replace('x=772', 'x="772"')
s = s[:start] + new + s[end:]
p.write_text(s, encoding='utf-8')
print('zoom 2 rebuilt with circles')
