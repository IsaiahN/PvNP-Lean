# Banked statement: what the traceless construction removes

Status: banked as a **characterization of the traceless-by-construction
property** (exact measurements, dial_67/68/69). It names the removal; it does
not claim a universal impossibility proof.

## The removal (orthogonalization)

The traceless layers are built by a weight matrix `W₁` that is
**orthogonal** (`W₁W₁ᵀ = nI`). Orthogonalization is the removal operation:

- **Weights removed:** every row has the same weight (`n/2`) — the weight
  distribution carries zero information.
- **Directions removed:** all eigenvalues equal (`nI`) — no singular
  direction carries more than any other; every mono-effective statistic
  aggregates to the mean.
- **Counts removed:** the count of each layer is not a sufficient statistic
  (the next layer's threshold sees patterns of equal weight).
- **Parity survives:** the only surviving coordinates are parity relations
  (`a⊕b⊕c⊕d=0`-type, dial_67/69) — information that requires *joint* readout
  of ≥4 gates, invisible to any instrument that reads gates independently
  or counts them.

## One-line version

Orthogonalization removes coordinate identity and every additive summary
(weight, spectrum, count, low-order moments); what remains is relational
structure (parity patterns of subsets), which has no poly-size summary of
the count type. That is the measured wall; the universal claim
("no instrument class ever") is not proven and not provable by search
(Case One shape).
