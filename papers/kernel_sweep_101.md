# ROOM 101 — EXHAUSTIVE KERNEL REDUCTION SWEEP (ALL 475 CANDIDATES)

MODE: grounded. Records-only control file; 0 Lean edits, 0 builds, 0 kernel receipts, no P vs NP claim.
Correction in force: only 26 of the 475 candidates were kernel-tested (`translate_95` 18 + `translate_100` 8).
This sweep puts **every one of the 475** through Lean against `FrontierRealImport100` / `FrontierTranslation95` / `FrontierTierC45..49`,
targeting `hAbs ∧ hPP` and the supporting `ExactEqualityFromCode56` / `thresholdComparisonEQ49`.
475 candidates, 10 batches of 50; 83 flagged currency-preserving by the first screen.

## Cross-comparison axis (user clarification)

Target `hAbs ∧ hPP` is a logical AND for `P encCNF ≠ NP encCNF`, but **either face found individually is a first-class landmark result**. Every sweep verdict therefore records `faces_touched` (`hAbs`, `hPP`, both, or neither) plus `constraint_signature` and `currency`. Once any candidate yields a kernel-checked implication toward one face, cross-compare it against the opposite face's candidate pool: shared mechanism, shared constraint signature, compatible shadow profile (Beigel 1994 both true; PSPACE kills `hAbs`; folklore kills `hPP`), and what exact additional ingredient the opposite face would need. This turns a single-face find into an immediate shortlist for the other.

| Batch | Candidates | First 5 |
|---|---:|---|
| b01 | 50 | MyBond92_Graph_theory_02, MyBond92_Decision_science_02, MyBond92_Surveying_02, MyBond92_VLSI_design_02, MyBond92_Affect_control_theory_02 |
| b02 | 50 | MyBond92_Geopolitics_Political_geography_02, MyBond92_Health_geography_02, MyBond92_Historical_geography_02, MyBond92_Infographics_02, MyBond92_Instrumentation_engineering_02 |
| b03 | 50 | MyBond92_Counter_offensive_02, MyBond92_Data_modeling_02, MyBond92_Database_management_02, MyBond92_Dissemination_02, MyBond92_Distance_education_02 |
| b04 | 50 | MyBond92_Bibliometrics_02, MyBond92_Biochemical_engineering_02, MyBond92_Biocybernetics_02, MyBond92_Bioeconomics_02, MyBond92_Bioengineering_02 |
| b05 | 50 | MyBond92_Entomology_02, MyBond92_Entrepreneurial_economics_02, MyBond92_Ergonomics_02, MyBond92_Ethnozoology_02, MyBond92_Ethology_02 |
| b06 | 50 | MyBond92_Network_science_02, MyBond92_Pharmacocybernetics_02, MyBond92_Psychological_02, MyBond92_Quantum_acoustics_02, MyBond92_Quantum_biology_02 |
| b07 | 50 | MyBond92_Hydrogenation_02, MyBond92_Langevin_dynamics_02, MyBond92_Laser_physics_02, MyBond92_Mathematical_chemistry_02, MyBond92_Mathematical_modelling_of_infectious_diseases_02 |
| b08 | 50 | MyBond92_Armor_02, MyBond92_Arms_race_02, MyBond92_Artillery_02, MyBond92_Assassination_02, MyBond92_Asymmetric_warfare_02 |
| b09 | 50 | MyBond92_Defense_industry_02, MyBond92_Defensive_02, MyBond92_Dental_hygiene_and_epidemiology_02, MyBond92_Dermatopathology_02, MyBond92_Digital_economy_02 |
| b10 | 25 | MyBond92_Socialist_economics_02, MyBond92_Socioeconomics_02, MyBond92_Sociotechnical_systems_theory_02, MyBond92_Synthetic_biology_02, MyBond92_Systematics_02 |
