from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

DATA-LOSS DERIVATION (user question, 30 Nov 2026) - what is degraded/transformed crossing a stratum seal:
 - Governing lines re-opened verbatim: Fig 4 :21-26 "The membrane is the boundary between the sizes, and the
   rule about what may cross it. Not a wall: a filter with a direction. Only methods cross up. Only head starts
   come down... A recording carried upward looks like knowledge and is a description of one occasion";
   Fig 4 :27-32 "The transform between scales loses information, and that is the point... take the round trip
   and measure the gap. The gap is not an error to eliminate. It is the measurement of what the coarser
   description cannot hold"; Fig 1 :76-78 round trip; Fig 12 :103-105 level remakes what lands on it.
 - The PNG to JPG parallel is exact: a seal keeps the reusable closure property and discards the occasion.
 - L to L2 (Savitch): discarded = the nondeterministic thread / guess sequence; carried = reachability in the
   configuration graph; gap = log^2 vs log, the cost of rebuilding reachability without the thread.
 - log stack to PSPACE seal: discarded = the exact exponent k, the strict separations between log^k levels,
   and the det/nondet distinction; carried = one bound "polynomial space" closed under squaring; gap = the
   round trip from the bound back to any particular rung does not match.
 - PSPACE seal to EXPSPACE seal: discarded = the whole internal structure of Stratum B; carried = "polynomial
   space" as an atom the exponential scale composes over; gap = the same fold repeated (squaring an exponential
   stays exponential).
 - Any seal crossed downward: discarded = the recording of the particular run; carried = a head start, the
   bound and method, not a replay (Fig 4 :25-26 a replay repeats a past success and cannot produce a new one).
 - Three consequences: (1) the rungs inside a stratum are the SHADOW of the loss at its upper seal — polyL,
   L3, L2, NL, L are the finer remnants of what PSPACE collapsed, not separate strata; (2) discarded detail
   reappears above as noise (Fig 13 :31-32 — Kepler conic sealed, mutual pulls re-enter); (3) the gap is the
   honest receipt, not an error, measured by round trip (Fig 1 :76-78) and used to mint (Fig 4 :36-37).

VISUAL CORRECTION 4 (user, 30 Nov 2026):
 - Panel 1c Stratum B now holds only the TIME rungs PH, NP, P; the log stack (polyL, DSPACE(log^3 n),
   DSPACE(log^2 n), NL, L) moved into Stratum C (the suspected L=NL boundary), where Savitch lands.
 - Zoom 2: P restored as an explicit dashed time-rung box with note "shares the ONE ground of stratum B";
   the user noted P was missing while NL and L were present.
 - Re-rendered and inspected p_np_venn_spine_opened.png. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
