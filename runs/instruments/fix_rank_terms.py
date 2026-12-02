from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')

repls = [
    ('padding arguments and adjacent-stratum transfer (P=NP implies EXP=NEXP; transfer up and down\n    the spine; what survives a padding)',
     'padding arguments and adjacent-frame transfer (P=NP implies EXP=NEXP; transfer inward and\n    outward between frames; what survives a padding)'),
    ('  - PADDING: the method crosses up, the instance does not (Fig 4 :22). P=NP implies EXP=NEXP; cannot\n    unpad, so collapses ascend and separations descend, neither a receipt. Membership and equality\n    survive; certificate structure, completeness, constructivity, reverse convertibility and ell-gap\n    scale lost. Level remakes method: polynomial vs exponential padding land on different strata.',
     '  - PADDING: the method is carried outward/inward across a membrane, the instance does not (Fig 4\n    :22, read under Fig 13 :4 as a change of role, not rank). P=NP implies EXP=NEXP; cannot unpad,\n    so a collapse in one frame constrains another frame, neither a receipt. Membership and equality\n    survive; certificate structure, completeness, constructivity, reverse convertibility and ell-gap\n    scale lost. The frame it lands on remakes the method: polynomial vs exponential padding land in\n    different frames.'),
    ('    at endpoints is not an NP-verifiable certificate discriminating adjacent pair. Reversers collapse\n    propagates upward (P=NP iff P=PH, NP subset P/poly implies PH=Sigma2, P=NP implies EXP=NEXP).',
     '    at endpoints is not an NP-verifiable certificate discriminating adjacent pair. Reversers: a collapse\n    propagates inward/outward across frames (P=NP iff P=PH, NP subset P/poly implies PH=Sigma2,\n    P=NP implies EXP=NEXP) — a change of role, not a step in rank (Fig 13 :4).'),
]
for old, new in repls:
    if old in s:
        s = s.replace(old, new, 1)
        print('replaced:', old[:45].replace('\n',' '))
    else:
        print('NOT FOUND:', old[:45].replace('\n',' '))
p.write_text(s, encoding='utf-8')
