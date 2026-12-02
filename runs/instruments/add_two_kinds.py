from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
s = p.read_text(encoding='utf-8')

# 1. Add the two open comparisons + EH analogue to panel 1 sidebar
old = '      <div style="color:#ffb0b0">NP ⊊ NEXPTIME — time hierarchy.</div>'
new = old + '''
      <div style="color:#d8a23a">EXP vs PSPACE — OPEN.</div>
      <div style="color:#d8a23a">EXP vs NEXP — OPEN (no time-axis seal).</div>
      <div style="color:#9fd8ff">EH = Σₖ^EXP sits between NEXP and EXPSPACE, analogue of PH inside PSPACE.</div>'''
assert old in s
s = s.replace(old, new, 1)

# 2. Add the missing stratum-B classes to the 1c Stratum B block
old2 = '      <text x="70" y="340" font-size="10.5" fill="#c0b0ea">Savitch\'s seal is the atom handed down from Stratum A</text>'
new2 = '''      <text x="70" y="340" font-size="10.5" fill="#c0b0ea">Savitch's seal is the atom handed down from Stratum A</text>
      <text x="70" y="360" font-size="10" fill="#93a7bd">also here (not drawn): PH, coNP, PP, #P, BPP, NC, P/poly — see overlap lens</text>'''
assert old2 in s
s = s.replace(old2, new2, 1)

# 3. Add a new panel 1d on the two kinds before panel 2
marker = '<div class="panel">\n  <h2>2 · The overlap lens'
idx = s.index(marker)

panel = '''<div class="panel">
  <h2>1d · The two kinds — states and structures (Fig 13 governs)</h2>
  <p class="sub">Fig 13 :74-76: "Everything else is a composition across the two kinds, never within one. <b>Two states never bond directly. It is not space-time but space, a structure, time.</b>" So P and NP (time states) cannot bond directly to the PSPACE rungs (space states) — a structure must sit between. Fig 13 :4-5: no rank, two kinds in lockstep, neither senior.</p>
  <div style="display:flex;gap:14px;align-items:flex-start;flex-wrap:wrap">
    <svg viewBox="0 0 900 300" role="img" aria-label="state structure state chain" style="flex:2 1 560px;min-width:0">
      <g font-family="system-ui,sans-serif" font-size="11">
        <rect x="40" y="40" width="220" height="60" rx="10" fill="#101c2b" stroke="#6cc6ff" stroke-width="2"/>
        <text x="150" y="66" text-anchor="middle" fill="#9fd8ff">TIME — a STATE</text>
        <text x="150" y="86" text-anchor="middle" fill="#dff1ff">P · NP · EXP · NEXP</text>
        <rect x="340" y="40" width="220" height="60" rx="10" fill="#1a160e" stroke="#d8a23a" stroke-width="2" stroke-dasharray="7 5"/>
        <text x="450" y="66" text-anchor="middle" fill="#ffe9bd">STRUCTURE — between</text>
        <text x="450" y="86" text-anchor="middle" fill="#dff1ff">spectrum · gradient · network</text>
        <rect x="640" y="40" width="220" height="60" rx="10" fill="#101c2b" stroke="#4fd18b" stroke-width="2"/>
        <text x="750" y="66" text-anchor="middle" fill="#9fffc0">SPACE — a STATE</text>
        <text x="750" y="86" text-anchor="middle" fill="#dff1ff">L · NL · polyL · PSPACE</text>
        <g stroke="#93a7bd" stroke-width="1.6" fill="none">
          <path d="M 260 70 L 340 70"/><path d="M 254 65 L 260 70 L 254 75"/>
          <path d="M 560 70 L 640 70"/><path d="M 554 65 L 560 70 L 554 75"/>
        </g>
        <text x="450" y="132" text-anchor="middle" font-size="10.5" fill="#c0b0ea">Fig 13 :76 — a gradient over space and one over time are DIFFERENT terms</text>
        <text x="450" y="152" text-anchor="middle" font-size="10.5" fill="#c0b0ea">because which state it is bonded to is part of what it is.</text>
        <g font-size="10.5" fill="#dff1ff">
          <text x="60" y="192">spectrum = ordering of bounds (L ⊂ L² ⊂ L³ ⊂ polyL ⊂ PSPACE)</text>
          <text x="60" y="214">gradient = spendable difference (Savitch square log n → log² n; the round-trip gap)</text>
          <text x="60" y="236">network = reductions and influence travelling between problems</text>
          <text x="60" y="266" fill="#ffb0b0">REVERSER: "space-time" as one fused substance — two kinds collapsed into one list (Fig 13 :37)</text>
        </g>
      </g>
    </svg>
    <div style="flex:1 1 240px;min-width:210px;font-size:11px;line-height:1.5;color:#93a7bd;background:#0b1320;border:1px solid #27405e;border-radius:8px;padding:10px 12px">
      <div style="color:#9fd8ff;font-weight:600;margin-bottom:6px">THE SIX TERMS (Fig 13)</div>
      <div>STATES — what a system is at a moment: space, time, energy.</div>
      <div>STRUCTURES — how those quantities are arranged: spectrum, gradient, network.</div>
      <div style="margin-top:8px;color:#9fffc0">Each step acts on one kind and yields the other; that alternation is the recursion (Fig 13 :29-32).</div>
      <div style="color:#d8a23a">The problem lives in the minimum set: space and time are both states, so their relation needs a structure.</div>
      <div style="color:#ffb0b0">No P=NP or P≠NP claim. This is the governing architecture, not a receipt.</div>
    </div>
  </div>
  <div class="legend">Fig 13 :74-76 is the rule the map now follows: compositions cross the two kinds, never stay within one. Two states (time and space) never bond directly; a structure mediates. The time-axis seals stay open, the space-axis seals are certified — not because one is senior, but because the structure bonded to each is a different term. No claim of P=NP or P≠NP.</div>
</div>

'''
s = s[:idx] + panel + s[idx:]
p.write_text(s, encoding='utf-8')
print('two-kinds panel added; relationships added')
