from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

old = '["Novelty search and quality diversity originals (Lehman Stanley novelty search objective less divergent search; MAP Elites quality diversity innovation engines archive niches behavior diversity; search for interestingness no objective; novelty relative archive not world; archive size reported achievement)","divergent search finds matters vs accumulate variety artifact milestone distinction reversers novelty distance authored archive behavior novelty ignores goal archive size as achievement","no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; evolutionary filters","a novelty-search result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]'

new = '["Novelty search and quality diversity originals (Lehman Stanley 2011 abandoning objectives novelty ignores objective k NN sparseness archive past individuals measure fitted domain external goal check needed stop deceptive maze 39 of 40 versus 3 of 40 only final position aligns goal; MAP Elites 1504.04909 coverage cells filled excludes performance solutions termination percent map cells filled archive container and stopping rule self referential; QD survey 2012.04322 archive tool compute novelty not outcome actual outcome final population coverage not high performing diverse collection; Frontiers 2016 behavior characterization alignment quality unaligned BC QD stop working entirely hard domains endless procession interesting artifacts hope; AI GA 1905.10985 innovation engines key innovation composable spreads niches foundation adaptive radiation habitat diversity milestone ground certified general AI; unifying framework 1708.09251 cover range types and contain best per type local quality per niche added condition collection management erosion churn)","novelty matters only same quantity acceptance test scores large far archive and compressible stateable cheaper confusion and ground checked artifact high score filled cell archived behavior output pipeline milestone needs real mass composes library actual newness MDL bargain ground check carry up nothing new here machinery worked answer known reversers distance authored archive novelty ignores goal archive size reported achievement",'
new += '"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; novelty relative atoms not world filters",'
new += '"a novelty-search result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]'

assert old in s, 'placeholder row not found'
s = s.replace(old, new, 1)
p.write_text(s, encoding='utf-8')
print('novelty row replaced with full provenance')

rec = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = rec.read_text(encoding='utf-8')
r += """
RUN 152 ADDENDUM - novelty-search room full report integrated after close:
  - Lehman & Stanley 2011: novelty search ignores the objective; the score is an archive-relative k-NN
    sparseness "fitted to the domain" (a distance authored from the archive), and an external goal check is
    still needed to stop. The deceptive-maze win (39/40 vs 3/40 runs) occurs only because final-position behavior
    happens to align with the goal — a large gap that is also compressible toward it.
  - MAP-Elites 1504.04909: coverage counts cells filled and "does not include the performance of the solutions
    in the filled cells"; termination can be a percentage of map cells filled, so the archive is both container
    and stopping rule — self-referential without an outside ground check.
  - QD survey 2012.04322: the archive was built as a tool to quantify coverage, not as the outcome; the actual
    outcome is the final population. Behavior-characterization alignment is the condition that separates mattering
    from mere variety — unaligned BCs can make QD "stop working entirely" in hard domains.
  - Innovation Engines 1905.10985: variety becomes a milestone only when a key innovation is composable and spreads
    across niches as a foundation — the "can we build this term?" guard and the MDL bargain. Habitat diversity is
    valuable; the milestone stays the ground-certified capability, not the number of artifacts minted.
  - Reversers: novelty as a distance authored from the archive; behavior novelty ignoring the goal; archive
    size/coverage reported as achievement. "Nothing new here — the machinery worked; the answer was already known."
  - No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap,
    or crosses to Boolean P vs NP. No P vs NP claim.
"""
rec.write_text(r, encoding='utf-8')
print('addendum appended')
