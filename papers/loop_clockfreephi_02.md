# Clock-free Phi increment 02: slice-2 prefix banked, crash region narrowed

Resume task after the slice-1 salvage (loop_clockfreephi_01). Slice
builds only; no whole-file runs of the pre-salvage file.

Result: PhiSlice2.lean (2992 lines: slice-1 prefix plus EBSumOfC,
OEvalnQ_succ_persist, stopIdx and monotonicity, PhiAuxStep/PhiAux
with soundness, out0Val, straightB/rfindNest facts, the sqbound
psi_bound block, hitDepth, the precSpine/sdSpine/spine_depth_guard
chain, altQ, and PhiStep/PhiRec with eval_empty_le_PhiRec soundness)
builds EXIT=0 standalone against the rebuilt SlotIIAtom olean
(warnings only). The same bytes are now banked as
lean/ClockFreePhiShadow.lean, replacing the slice-1 prefix.

Crash region update: the whole-file crash segment is now known to
lie strictly after line 2992 of the pre-salvage file (Phi minimum
definition, depth-measure size lemmas, spine_depth_guard_sq, and
the substitution sections). PhiSlice3 (through the rfindNest
closed-component crossings, line 3683) is the next bisection
slice; the product-crossing and persistence tail remains
unverified. Suspects noted but not yet indicted: the leaked
set_option maxHeartbeats 400000 in before PhiStep (line ~2552 of
the pre-salvage file) -- but PhiStep and its soundness are inside
the now-green slice 2, so that suspect is cleared by this build;
remaining suspects are in the substitution tail (decide/norm_num
on concrete codes, LB recursion arithmetic).

Memory diagnosis (user-reported, updated): the whole-file crashes
were repeated memory errors, i.e. resource exhaustion, likely from
concurrent lake builds by multiple rooms in this tree competing
for memory alongside a 172KB file, rather than a single ill-formed
declaration. Evidence: slice 1 passed twice standalone; slice 2
passed standalone serialized (EXIT=0 above) after the same file
crashed whole-file runs; a SlotIIAtom rebuild concurrently failed
only at replacing its olean artifact (operation not permitted,
other rooms' processes holding it), and a later serialized rebuild
succeeded EXIT=0. Protocol from here: one lean build at a time,
check for other lake/lean processes before starting a slice build
and wait/retry instead of competing; treat a slice OOM or timeout
under contention as a resource signal, retry the same slice
alone, and only bisect further if it cannot build alone. Slice
outcomes are recorded as pass-alone vs contention per slice.

Prevention rule unchanged: append only verified-green sections,
one increment at a time, commit per green append, no
maxRecDepth/maxHeartbeats escalation as a fix. Slice scratch files
are deleted once their content is banked.

No claim change: clock-free Phi unification remains open until the
Phi statement and both substitutions are proved; persistence
UNKNOWN both clocks; minimum stays 7. No filler claim, no P=NP or
P-neq-NP claim.
