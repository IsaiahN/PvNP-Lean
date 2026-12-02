from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

start_marker = '<h2>1e · The arrangement chain — how the six generate the spine</h2>'
si = s.index(start_marker)
panel_start = s.rindex('<div class="panel">', 0, si)
panel_end = s.index('<div class="panel">', si)
close = s.rindex('</div>', 0, panel_end)

new = '''<div class="panel">
  <h2>1e · The arrangement chain, with every proved relation attached</h2>
  <p class="sub">One chain run twice, once per state. <b>Blue dashed = time rung</b>, <b>teal = sealed space rung</b>, <b>purple dashed = nonuniform</b>, <b>amber = suspected boundary</b>. Every proved relation from the ledger is drawn as an arrow between the rungs it relates; seals are merged circles. Nothing here is a new claim - each arrow carries its world receipt.</p>
  <svg viewBox="0 0 900 780" role="img" aria-label="arrangement chain with proved relations" style="width:100%;height:auto;display:block">
    <g font-family="system-ui,sans-serif">
      <!-- spectrum spine -->
      <line x1="450" y1="120" x2="450" y2="560" stroke="#d8a23a" stroke-width="2"/>
      <text x="450" y="112" text-anchor="middle" font-size="10" fill="#d8a23a">SPECTRUM (ordering of bounds)</text>
      <text x="450" y="150" text-anchor="middle" fill="#d8a23a" font-size="11">exp</text>
      <text x="450" y="310" text-anchor="middle" fill="#d8a23a" font-size="11">poly</text>
      <text x="450" y="420" text-anchor="middle" fill="#d8a23a" font-size="11">log</text>

      <!-- ===== TIME LANE (left) ===== -->
      <text x="150" y="96" text-anchor="middle" fill="#9fd8ff" font-size="11" font-weight="600">TIME — a state</text>
      <circle cx="150" cy="150" r="28" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="150" y="154" text-anchor="middle" fill="#dff1ff">EXP</text>
      <circle cx="300" cy="150" r="28" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="300" y="154" text-anchor="middle" fill="#dff1ff">NEXP</text>
      <circle cx="150" cy="300" r="28" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="150" y="304" text-anchor="middle" fill="#dff1ff">P</text>
      <circle cx="300" cy="300" r="28" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8" stroke-dasharray="6 4"/>
      <text x="300" y="304" text-anchor="middle" fill="#dff1ff">NP</text>
      <circle cx="150" cy="390" r="24" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.6" stroke-dasharray="5 4"/>
      <text x="150" y="394" text-anchor="middle" fill="#dff1ff">BPP</text>
      <circle cx="300" cy="390" r="24" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.6" stroke-dasharray="5 4"/>
      <text x="300" y="394" text-anchor="middle" fill="#dff1ff">coNP</text>
      <circle cx="225" cy="225" r="26" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.6" stroke-dasharray="5 4"/>
      <text x="225" y="229" text-anchor="middle" fill="#dff1ff">PH</text>

      <!-- ===== SPACE LANE (right) ===== -->
      <text x="700" y="96" text-anchor="middle" fill="#9fffc0" font-size="11" font-weight="600">SPACE — a state</text>
      <circle cx="700" cy="150" r="34" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="700" y="146" text-anchor="middle" fill="#9fffc0">EXPSPACE</text>
      <text x="700" y="162" text-anchor="middle" fill="#9fffc0">= NEXPSPACE</text>
      <circle cx="700" cy="300" r="34" fill="#101c2b" stroke="#4fd18b" stroke-width="3"/>
      <text x="700" y="296" text-anchor="middle" fill="#9fffc0">PSPACE</text>
      <text x="700" y="312" text-anchor="middle" fill="#9fffc0">= NPSPACE</text>
      <circle cx="630" cy="400" r="24" fill="#101c2b" stroke="#6cc6ff" stroke-width="1.8"/>
      <text x="630" y="404" text-anchor="middle" fill="#dff1ff">L</text>
      <circle cx="775" cy="400" r="24" fill="#101c2b" stroke="#d8a23a" stroke-width="2" stroke-dasharray="6 4"/>
      <text x="775" y="404" text-anchor="middle" fill="#ffe9bd">NL</text>
      <ellipse cx="700" cy="400" rx="105" ry="58" fill="none" stroke="#d8a23a" stroke-width="1.5" stroke-dasharray="8 6"/>
      <text x="700" y="478" text-anchor="middle" fill="#ffe9bd" font-size="10">L = NL ?  suspected - log does not absorb the square</text>

      <!-- nonuniform -->
      <circle cx="700" cy="560" r="30" fill="#101c2b" stroke="#c0b0ea" stroke-width="1.8" stroke-dasharray="7 5"/>
      <text x="700" y="564" text-anchor="middle" fill="#c0b0ea">P/poly</text>

      <!-- ===== PROVED RELATIONS AS ARROWS ===== -->
      <g stroke="#9fd8a8" stroke-width="1.6" fill="none">
        <path d="M 178 300 L 268 300"/><path d="M 262 295 L 268 300 L 262 305"/>
        <path d="M 178 150 L 268 150"/><path d="M 262 145 L 268 150 L 262 155"/>
        <path d="M 660 400 L 745 400"/><path d="M 739 395 L 745 400 L 739 405"/>
        <path d="M 172 378 L 282 352"/>
        <path d="M 150 272 L 150 182"/><path d="M 145 188 L 150 182 L 155 188"/>
        <path d="M 300 272 L 300 182"/><path d="M 295 188 L 300 182 L 305 188"/>
        <path d="M 700 266 L 700 188"/><path d="M 695 194 L 700 188 L 705 194"/>
        <path d="M 644 380 L 686 330"/><path d="M 679 332 L 686 330 L 685 337"/>
        <path d="M 758 380 L 716 330"/><path d="M 715 337 L 716 330 L 722 332"/>
        <path d="M 246 234 C 420 300, 540 300, 664 292"/>
        <path d="M 176 316 C 380 420, 540 470, 668 552"/>
        <path d="M 174 404 C 380 500, 540 520, 668 556"/>
        <path d="M 174 380 C 240 372, 200 360, 205 356"/>
      </g>
      <g stroke="#d9a1a1" stroke-width="1.6" fill="none">
        <path d="M 247 352 C 420 460, 540 500, 668 546"/>
      </g>
      <g font-size="9.5" fill="#9fd8a8">
        <text x="205" y="292">⊆</text>
        <text x="205" y="142">⊆</text>
        <text x="700" y="396" text-anchor="middle" fill="#ffe9bd">⊆</text>
        <text x="196" y="366">⊆</text>
        <text x="120" y="230">P ⊊ EXP</text>
        <text x="316" y="230">NP ⊊ NEXP</text>
        <text x="712" y="230">PSPACE ⊊ EXPSPACE</text>
        <text x="600" y="366">L ⊊ PSPACE</text>
        <text x="726" y="366">NL ⊊ PSPACE</text>
        <text x="330" y="266">PH ⊆ PSPACE</text>
        <text x="330" y="470">P ⊆ P/poly</text>
        <text x="330" y="522">BPP ⊆ P/poly</text>
        <text x="186" y="352">BPP ⊆ Σ₂∩Π₂</text>
      </g>
      <g font-size="9.5" fill="#d9a1a1">
        <text x="420" y="486">Σ₂∩Π₂ ⊄ SIZE(n^k) ∀k — Kannan 1982 (proved unconditional)</text>
      </g>
      <g font-size="9.5" fill="#93a7bd">
        <text x="40" y="440">P = NP ⟺ P = coNP  (proved equivalence; which side holds is open)</text>
        <text x="740" y="452" fill="#d8a23a">NL = coNL — proved complement seal</text>
        <text x="620" y="446" text-anchor="middle" fill="#ffe9bd" font-size="9.5">FACTORING ∈ NP∩coNP</text>
      </g>

      <!-- spectrum containment arrows -->
      <g stroke="#4a4a6a" stroke-width="1.2" fill="none">
        <path d="M 450 150 L 450 296"/><path d="M 444 290 L 450 296 L 456 290"/>
        <path d="M 450 324 L 450 410"/><path d="M 444 404 L 450 410 L 456 404"/>
      </g>

      <!-- seals legend -->
      <text x="40" y="640" fill="#9fffc0" font-size="10.5">SEALS (merged circles): PSPACE=NPSPACE and EXPSPACE=NEXPSPACE by Savitch 1970; NL=coNL by Immerman-Szelepcsenyi. Suspected: L=NL (log does not absorb the square).</text>
      <text x="40" y="662" fill="#ffb0b0" font-size="10.5">OPEN SEALS (open circles): P=NP? and NP=coNP? at time/poly; EXP=NEXP? at time/exp. No time-axis seal theorem exists.</text>
      <text x="40" y="684" fill="#93a7bd" font-size="10.5">Every arrow above carries a world receipt (Savitch, hierarchy theorems, Immerman-Szelepcsenyi, Sipser-Gacs-Lautemann, Adleman, Kannan, AKS).</text>
      <text x="40" y="706" fill="#93a7bd" font-size="10.5">The chain arranges them; it does not certify them. Fig 9 :60 - a filter never hands you a verdict.</text>
      <text x="40" y="736" fill="#ffb0b0" font-size="10.5">REVERSERS: fusing the two states into "space-time"; reading a seal the composition did not certify.</text>
      <text x="40" y="760" fill="#93a7bd" font-size="10.5">No P=NP or P!=NP claim. No ground-certified receipt.</text>
    </g>
  </svg>
</div>'''

s = s[:panel_start] + new + s[close + len('</div>'):]
p.write_text(s, encoding='utf-8')
print('panel 1e rebuilt with all proved relations attached')
