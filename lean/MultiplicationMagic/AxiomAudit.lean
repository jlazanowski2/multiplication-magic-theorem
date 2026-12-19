/-
  MultiplicationMagic/AxiomAudit.lean
  AUTOMATED ZERO-SORRY / ZERO-NATIVE-DECIDE AXIOM AUDIT
  Runs `#print axioms` on EVERY headline theorem across all 21 library modules.
  Only standard Lean core axioms (`propext`, `Quot.sound`, `Classical.choice`) are permitted;
  ZERO `sorryAx` and ZERO `Lean.ofReduceBool`!
-/
import MultiplicationMagic

open MultiplicationMagic

-- [Module 1: Basic.lean]
#print axioms sumInt_chi_orthog

-- [Module 2: LemmaStar.lean — Universal Pillar 1 (ALL r >= 4 -> infinity)]
#print axioms generalized_lemma_star_core
#print axioms generalized_lemma_star_even
#print axioms generalized_lemma_star_odd

-- [Module 3: Column4Ignition.lean — End-to-End Cols 1-4 + Col 5 Leaves (ALL b -> infinity)]
#print axioms oddMultBit_localization
#print axioms pauli4Sum_add_quadratic
#print axioms pauli4Sum_of_isQuadratic
#print axioms pauli4Sum_linear_bij
#print axioms pauli4Sum_multColFn_scale
#print axioms zero_magic_col1_all_b
#print axioms zero_magic_col2_all_b
#print axioms zero_magic_col3_all_b
#print axioms column4_single_ccz_magic_all_b
#print axioms column4_two_leaf_clifford
#print axioms column5_three_leaf_clifford

-- [Module 4: SelfSimilarFolding.lean — Universal Pillar 4 Crown Jewel (ALL k >= 6, 7 -> infinity)]
#print axioms b_sq_odd_all
#print axioms S_up_step
#print axioms D_k_pair_step
#print axioms Phi_step
#print axioms Phi_mod4_eq_one

-- [Module 5: LocalTheorems.lean — All 13 k-Independent Local Theorems of Theorems E.1, F, G]
#print axioms thm_E1_local
#print axioms thm_F_L1a_jdom
#print axioms thm_F_L1b_ne_abs
#print axioms thm_F_L2a_diag_generic
#print axioms thm_F_L2b_diag_special
#print axioms thm_F_L2c_offdiag_G16
#print axioms thm_F_L2d_offdiag_ne_bijection
#print axioms thm_F_L2e_boundary_0H
#print axioms thm_G_L3a_boundary_HH
#print axioms thm_G_L3b_P_ratio
#print axioms thm_G_L3c_mid_dM2
#print axioms thm_G_4orbit_matrices
#print axioms thm_G_K4_mid

-- [Modules 6-10: Global 2D Fourier Bridge & Strong Induction (ALL k >= 6, 7 -> infinity)]
#print axioms pauli4Sum_eq_512_T4_total
#print axioms T4_total_D4_collapse
#print axioms indHyp_all
#print axioms all_moments_div_4K
#print axioms sub_q_split_parseval

-- [Modules 11-12: Master Theorem F — Diagonal Even Moment mod 8 (ALL k >= 7)]
#print axioms sum_diag_even_mod8

-- [Modules 13-15: Master Theorem G — Diagonal Odd Sqdiff Parity mod 2 (ALL k >= 7)]
#print axioms odd_sqdiff_00_div_8K
#print axioms uns2_mid_zero
#print axioms uns2_bulk_symm
#print axioms sum_diag_sq4_mod2

-- [Module 16: UniversalLaw.lean — UNCONDITIONAL END-TO-END UNIVERSAL MULTIPLICATION MAGIC LAW!]
#print axioms odd_pow4_split
#print axioms theorem_D_split_parseval
#print axioms master_2pow8k_minus_33_assembly
#print axioms orbitSummaryOfMult
#print axioms T4_total_exact_2adic
#print axioms universal_multiplication_magic_law_all_k_all_b
#print axioms base_case_k6_exact
#print axioms verified_D6_to_D10_odd

-- [Module 17: GowersU3.lean — Exact Gowers U^2 / U^3 & N_odd Cube-Counting Bridge]
#print axioms sum_wht_fourth_eq_gowers2
#print axioms pauli4Sum_eq_two_pow_mul_gowers3
#print axioms pauli4Sum_eq_N_odd
#print axioms pauli4Sum_affine_bij

-- [Module 18: AdditionCarry.lean — Closed-Form Binary Addition-Carry Law (ALL k >= 1)]
#print axioms addition_carry_U2_exact
#print axioms addition_carry_U3_exact
#print axioms addition_carry_pauli4_exact
#print axioms addition_carry_D_odd
#print axioms pauli4Sum_addCarryFn_eq_32_gFn

-- [Module 19: IrreducibleReduction.lean — 3-Qubit Irreducible Core h_k & Col 4-5 Addition Bridge]
#print axioms pauli4Sum_multColFn_eq_1024_coreFn
#print axioms pauli4Sum_coreFn_eq_32_hFn
#print axioms pauli4Sum_multColFn_eq_32768_hFn
#print axioms col4_bridge_exact
#print axioms h4_pauli4_eq_g2
#print axioms core5_equiv_addCarry3_exact
#print axioms h5_pauli4_eq_g3
#print axioms column5_exact_magic_all_b
#print axioms universal_irreducible_hFn_law
#print axioms universal_multiplication_magic_law_b_indep

-- [Module 20: TransitionColumn.lean — RM(1,3) Carry-Transfer Spectrum & Exact Transition-Column Law]
#print axioms pauli4Sum_transCoreFn_eq_32_transRedFn
#print axioms P_fast_iter_spectral
#print axioms carrySubSum_spectral
#print axioms transition_column_U3_exact
#print axioms transition_column_pauli4_exact
#print axioms transition_core_pauli4_exact
#print axioms transition_column_m3_256_25
#print axioms transition_column_D_odd

-- [Module 21: BaseCaseK6.lean — Pure-Kernel Certified k = 6 Base Case & Sharp k >= 6 Universal Law]
#print axioms NTree.shift_pauli4_eq
#print axioms h6_pauli4_exact
#print axioms universal_irreducible_hFn_law_all_k6
#print axioms universal_multiplication_magic_law_all_k6
