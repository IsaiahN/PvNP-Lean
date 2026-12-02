from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

marker = '<div class="panel">\n  <h2>2 · The overlap lens'
assert marker in s

panel = '''<div class="panel">
  <h2>1e · The arrangement chain — how the six generate the spine</h2>
  <p class="sub">One chain run twice, once per state. <b>Blue = time lane</b> (left), <b>green = space lane</b> (right), the <b>spectrum</b> runs between them and fixes the containment order. At each bound the <b>gradient</b> (deterministic, solid) and the <b>network</b> (nondeterministic, dashed) land as two rungs — and a <b>seal</b> is where they merge into one circle.</p>
  <svg viewBox="0 0 900 640" role="img" aria-label="arrangement composition chain" style="width:100%;height:auto;display:block">
    <g font-family="system-ui,sans-serif" font-size="10.5">
      <text x="450" y="24" text-anchor="middle" font-size="12" fill="#dff1ff">STATE  ->  SPECTRUM  ->  GRADIENT | NETWORK  ->  BOUND</text>
      <text x="450" y="40" text-anchor="middle" font-size="9.5" fill="#93a7bd">Fig 13 :74-76 two states never bond directly - the structure sits between them</text>

      <!-- spectrum spine -->
      <line x1="450" y1="70" x2="450" y2="560" stroke="#d8a23a" stroke-width="2.5"/>
      <text x="450" y="68" text-anchor="middle" font-size="10" fill="#d8a23a">SPECTRUM (ordering of bounds)</text>

      <!-- level: exp -->
      <text x="450" y="112" text-anchor="middle" fill="#d8a23a">exp</text>
      <circle cx="200" cy="130" r="30" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="200" y="134" text-anchor="middle" fill="#dff1ff">EXP</text>
      <circle cx="320" cy="130" r="30" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="320" y="134" text-anchor="middle" fill="#dff1ff">NEXP</text>
      <text x="260" y="176" text-anchor="middle" fill="#ffb0b0">open - no time seal</text>
      <circle cx="700" cy="130" r="34" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="700" y="128" text-anchor="middle" fill="#9fffc0">EXPSPACE</text>
      <text x="700" y="144" text-anchor="middle" fill="#9fffc0">= NEXPSPACE</text>
      <text x="700" y="180" text-anchor="middle" fill="#9fffc0">sealed (Savitch)</text>
      <path d="M 350 130 C 420 130, 560 130, 662 130" stroke="#3a4a5a" stroke-width="1.2" fill="none" stroke-dasharray="4 4"/>
      <text x="505" y="124" text-anchor="middle" fill="#5a6a7a" font-size="9">history written into space</text>

      <!-- level: poly -->
      <text x="450" y="252" text-anchor="middle" fill="#d8a23a">poly</text>
      <circle cx="200" cy="280" r="30" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="200" y="284" text-anchor="middle" fill="#dff1ff">P</text>
      <circle cx="320" cy="280" r="30" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="320" y="284" text-anchor="middle" fill="#dff1ff">NP</text>
      <text x="260" y="326" text-anchor="middle" fill="#ffb0b0">open - no time seal</text>
      <circle cx="700" cy="280" r="34" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="700" y="278" text-anchor="middle" fill="#9fffc0">PSPACE</text>
      <text x="700" y="294" text-anchor="middle" fill="#9fffc0">= NPSPACE</text>
      <text x="700" y="330" text-anchor="middle" fill="#9fffc0">sealed (Savitch)</text>
      <path d="M 350 280 C 420 280, 560 280, 662 280" stroke="#3a4a5a" stroke-width="1.2" fill="none" stroke-dasharray="4 4"/>
      <text x="505" y="274" text-anchor="middle" fill="#5a6a7a" font-size="9">history written into space</text>

      <!-- level: log -->
      <text x="450" y="392" text-anchor="middle" fill="#d8a23a">log</text>
      <circle cx="620" cy="410" r="28" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8"/>
      <text x="620" y="414" text-anchor="middle" fill="#dff1ff">L</text>
      <circle cx="780" cy="410" r="28" fill="#101c2b" stroke="#d8a23a" stroke-width="2" stroke-dasharray="6 4"/>
      <text x="780" y="414" text-anchor="middle" fill="#ffe9bd">NL</text>
      <circle cx="700" cy="410" r="58" fill="none" stroke="#d8a23a" stroke-width="1.6" stroke-dasharray="8 6"/>
      <text x="700" y="486" text-anchor="middle" fill="#ffe9bd">L = NL ?  suspected - log does not absorb the square</text>
      <text x="260" y="414" text-anchor="middle" fill="#93a7bd">(no time rung at log)</text>

      <!-- containment arrows along spectrum -->
      <g stroke="#4a4a6a" stroke-width="1.2" fill="none">
        <path d="M 450 130 L 450 250"/><path d="M 444 244 L 450 250 L 456 244"/>
        <path d="M 450 330 L 450 384"/><path d="M 444 378 L 450 384 L 456 378"/>
      </g>
      <text x="462" y="246" font-size="9" fill="#6a6a8a">larger bound</text>
      <text x="462" y="382" font-size="9" fill="#6a6a8a">smaller bound</text>

      <!-- footer rules -->
      <text x="40" y="560" fill="#c0b0ea" font-size="10.5">gradient = deterministic (one directed, spendable path) · network = nondeterministic (branching paths)</text>
      <text x="40" y="580" fill="#ffb0b0" font-size="10.5">REVERSERS: fusing the two states into "space-time"; reading a seal the composition did not certify.</text>
      <text x="40" y="600" fill="#93a7bd" font-size="10.5">The algebra arranges every rung and marks every seal; it certifies none. Fig 9 :60 - a filter never hands you a verdict.</text>
      <text x="40" y="622" fill="#93a7bd" font-size="10.5">No P=NP or P!=NP claim. No ground-certified receipt.</text>
    </g>
  </svg>
</div>

'''
s = s.replace(marker, panel + marker, 1)
p.write_text(s, encoding='utf-8')
print('arrangement chain panel inserted')
