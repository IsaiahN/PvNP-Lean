# Salvage — clock-free Phi crash prefix

Salvage record: the clock-free Phi room hit its API key limit while
bisecting a whole-file lake crash on lean/ClockFreePhiShadow.lean
(user-reported repeated crashes on whole-file runs; main session had
started one reproduction run, terminated it on user instruction, and
deleted its log -- prevention, not reproduction, from here).

Banked: the verified green prefix only. PhiSlice1.lean (first 815 lines
of the room's prefix slices) builds EXIT=0 standalone (verified twice by
main session, identical bytes now at lean/ClockFreePhiShadow.lean);
0 sorryAx in output.

Not banked: everything past the slice-1 prefix in the original crashed
file. The full pre-salvage file and PhiSlice2/PhiSlice3 remain as
untracked files in the working tree for bisection resumption, with a
backup copy at AppData/Local/Temp/opencode/phi-salvage/. The crashing
declaration segment is therefore between the slice-1 prefix and
PhiSlice2's endpoint; pinpointing it is the resume task (slice builds
only, never whole-file runs).

Prevention rule going forward: incremental prefix builds; commit only
sections appended to a verified-green prefix; no maxRecDepth/maxHeartbeats
escalation as a fix.

No claim change: clock-free Phi unification remains open; persistence
UNKNOWN both clocks; minimum stays 7.
