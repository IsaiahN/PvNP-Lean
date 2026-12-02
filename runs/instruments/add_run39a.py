from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a design-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a design-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Optics / photonics originals (Fermat least-time principle/Snell; Huygens-Fresnel wavelets; Abbe sine condition; Fourier optics plane-wave spectrum; Einstein stimulated emission laser; Gabor holography/transform; photonic crystals Yablonovitch-John)\",\"continuous variational/wave/Fourier physics; Abbe space-bandwidth and Gabor redundancy are continuous signal terms, not the ell-advice gap; holography is analog wavefront encoding, not a SAT antichecker; photonic-computing speedups are aspirational and hardware/analog-conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; speedups conditional on analog model\",\"an optics/photonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + design-theory = NO premise discharged; no SAT-A; crossings conditional/oracle-relative; no receipt;'
new = 'all closures + optics/photonics = NO premise discharged; analog speedups conditional; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 39, part 1: optics / photonics (2026-11-29)

Opened Fermat's principle, Huygens-Fresnel wavelets, the Abbe sine condition,
Fourier optics, Einstein's stimulated emission, Gabor holography/transform and
photonic crystals. These are continuous variational, wave-superposition, Fourier,
emission and band-structure results; Abbe space-bandwidth and Gabor redundancy are
continuous signal terms, not the ell-advice gap; holography is analog wavefront
encoding, not a SAT antichecker; photonic-computing speedups are aspirational and
hardware/analog-conditional. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an optics/photonics
result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
