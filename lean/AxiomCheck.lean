import PrimesLargeModuli

/-!
# Axiom Verification for All 16 Exported Theorems in `PrimesLargeModuli`

Expected output: every declaration depends ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

-- Part I: Fixed-a Full-Prime |Delta| Beyond 21/40 (7 theorems)
#print axioms M3FixedCert.m3_pascadi_prop12_1_algebra
#print axioms M3FixedCert.m3_smooth_core_pieces
#print axioms M3FixedCert.m3_smooth_vbounds_pieces
#print axioms M3FixedCert.m3_kfactor_pinfree_q3
#print axioms M3FixedCert.m3_kfactor_strict_k3
#print axioms M3FixedCert.m3_kfactor_strict_k4_ladder
#print axioms M3FixedCert.m3_kfactor_strict_k4_prop12_1

-- Part II: Uniform-in-a Type II Floor L = 1/4+, Smooth EH(1/2 + 10^-3), & Pin-Free 5-Factor (9 theorems)
#print axioms M3UniformCert.m3_br03_diag_and_deg
#print axioms M3UniformCert.m3_br03_offdiag_r1
#print axioms M3UniformCert.m3_br03_offdiag_r2
#print axioms M3UniformCert.m3_secondprop_plus_all_ratios
#print axioms M3UniformCert.m3_br03_smooth_continuum_delta1e3
#print axioms M3UniformCert.m3_hb_collapse_zero_typeIII
#print axioms M3UniformCert.m3_hb_k10_five_boxes
#print axioms M3UniformCert.m3_smooth_delta1e3_part2_continuum
#print axioms M3UniformCert.m3_m5_pinfree_families_and_density
