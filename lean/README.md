# MultiplicationMagic — Pure Lean 4.36.0 Formalization

Pure core **Lean 4.36.0** machine-checked formalization (**37,486 lines**, **974 theorems**, **21 library modules + `AxiomAudit.lean`**, **zero Mathlib dependencies**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, **zero `maxHeartbeats` overrides**) proving the central integer identities of Theorems 1.1–1.4 in *Exact 2-Rényi Stabilizer Entropy Laws for Binary Addition and Multiplication*:

1. **Exact Gowers $U^2$/$U^3$/$N_{\mathrm{odd}}$ Bridge (`GowersU3.lean`):**
   $\mathrm{Pauli}_4(m, f) = 2^m\,\mathrm{G}_3(m, f) = 2^m(2^{4m} - 2\,N_{\mathrm{odd}}(m, f))$ and affine bijection invariance (`pauli4Sum_affine_bij`).
2. **Exact Binary Addition-Carry Law (`AdditionCarry.lean`):**
   `addition_carry_U2_exact`, `addition_carry_pauli4_exact`, `addition_carry_D_odd`, and `pauli4Sum_addCarryFn_eq_32_gFn`:
   $$5 \cdot \mathrm{Pauli}_4(2k, c_k) = (2^{4k-3} + 15\cdot 2^{k-1} - 7)\cdot 2^{6k+3} \quad (\forall k \ge 1), \qquad v_2(N_{\mathrm{odd}}(g_k)) = 4k - 2 \quad (\forall k \ge 2).$$
3. **$\mathrm{RM}(1,3)$ Carry-Transfer Spectral Theorem & Transition-Column Law (`TransitionColumn.lean`):**
   `carrySubSum_spectral` (exact diagonalization over $\mathbb{Z}[1/105]$ with eigenvalues $\{256, 128, 64, 32, 16\}$), `transition_column_pauli4_exact`, `transition_core_pauli4_exact`, `transition_column_m3_256_25`, and `transition_column_D_odd`:
   $$5 \cdot \mathrm{Pauli}_4(2m+1, T_m^{\mathrm{red}}) = (11\cdot 2^{4m} + 210\cdot 2^{2m} + 660\cdot 2^m + 224)\cdot 2^{6m} \quad (\forall m \ge 1).$$
4. **3-Qubit Irreducible Reduction, Col 4–5 Addition Bridge, & Sharp $k \ge 6$ Multiplication 2-Adic Lock (`IrreducibleReduction.lean`, `BaseCaseK6.lean`, `Basic.lean`–`UniversalLaw.lean`):**
   `pauli4Sum_multColFn_eq_32768_hFn` ($\forall k \ge 4$), `h4_pauli4_eq_g2` ($32/11$), `h5_pauli4_eq_g3` / `column5_exact_magic_all_b` ($512/113$), kernel-certified `h6_pauli4_exact` ($2^{15}/3{,}179$, $v_2(N_{\mathrm{odd}}(h_6)) = 12$), and:

```lean
theorem universal_irreducible_hFn_law_all_k6 (k : Nat) (hk : k ≥ 6) :
    ∃ D_k : Nat, D_k % 2 = 1 ∧
      pauli4Sum (2 * k - 5) (hFn k) = (D_k : Int) * (2 : Int) ^ (2 * k + 8) ∧
      (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * k - 5) (hFn k) =
        (D_k : Int) * (2 : Int) ^ (10 * k - 25) ∧
      ∃ q_odd : Nat, q_odd % 2 = 1 ∧
        N_odd (2 * k - 5) (hFn k) = 2 ^ 12 * q_odd
```

## Building & Axiom Audit

Requires Lean 4.36.0 (`leanprover/lean4:v4.36.0`, zero external packages, builds 100% offline):

```bash
cd lean
lake build
lake env lean MultiplicationMagic/AxiomAudit.lean
```

- **Reference build on the original workstation:** **46/46 jobs**, **0 errors**, **0 warnings**, **5 min 35 s** (335s wall clock on a multi-core Windows workstation; slowest individual modules: `TransitionColumn` 77s, `DiagonalSqDiff` 43s, `GlobalInduction` 37s, `SelfSimilarFolding` 33s, `LocalTheorems` 33s, `LemmaStar` 33s, `BaseCaseK6` 24s).
- **Axiom audit:** All **82 audited declarations** in `AxiomAudit.lean` depend exclusively on a subset of Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorryAx`** and **zero `Lean.ofReduceBool`**.

## Module Inventory (21 Library Modules + AxiomAudit)

### Core $k \ge 7$ Odd-Multiplication Proof (16 Modules, 31,312 Lines)
1. **[`Basic.lean`](MultiplicationMagic/Basic.lean)** (407 lines, 39 theorems) — Core definitions (`bit`, `multBit`, `signBit`, `dot2`, `chi`, `sumInt`, `sumNat`, `wht`, `allRange`) and WHT orthogonality.
2. **[`LemmaStar.lean`](MultiplicationMagic/LemmaStar.lean)** (924 lines, 18 theorems) — Generalized Lemma $\star$ ($\forall r \ge 4$).
3. **[`Column4Ignition.lean`](MultiplicationMagic/Column4Ignition.lean)** (1,618 lines, 58 theorems) — Bit-width scaling ($\forall b \ge k$), zero-magic Columns 1–3, Column-4 $32/11$, and Col 4/5 quadratic leaf decompositions.
4. **[`SelfSimilarFolding.lean`](MultiplicationMagic/SelfSimilarFolding.lean)** (1,702 lines, 24 theorems) — Self-similar binary folding $\Phi(k) \equiv 1 \pmod 4$ ($\forall k \ge 7$).
5. **[`LocalTheorems.lean`](MultiplicationMagic/LocalTheorems.lean)** (1,870 lines, 99 theorems) — All 13 $k$-independent local theorems of Theorems E.1, F, and G.
6. **[`Fourier2D.lean`](MultiplicationMagic/Fourier2D.lean)** (2,033 lines, 63 theorems) — 2D WHT, Wiener-Khinchin, top-bit elimination (`pauli4Sum_eq_512_T4_total`), and $D_4$ collapse (`T4_total_D4_collapse`).
7. **[`InductiveCore.lean`](MultiplicationMagic/InductiveCore.lean)** (2,929 lines, 75 theorems) — $G_8$ transversal WHT, $J$-projections, and Family 1 $(0,0)$.
8. **[`InductiveStructure.lean`](MultiplicationMagic/InductiveStructure.lean)** (2,146 lines, 31 theorems) — `IndHyp`, boundary $(H-1, H-1)$, and Family 2.
9. **[`GlobalInduction.lean`](MultiplicationMagic/GlobalInduction.lean)** (3,226 lines, 35 theorems) — Family 3 & Family 4 inductive steps and $4K$ divisibilities.
10. **[`MasterInduction.lean`](MultiplicationMagic/MasterInduction.lean)** (777 lines, 16 theorems) — Strong induction `indHyp_all` ($\forall k \ge 6$) and Split-Parseval (`sub_q_split_parseval`, $\forall k \ge 7$).
11. **[`DiagEvenLocal.lean`](MultiplicationMagic/DiagEvenLocal.lean)** (2,191 lines, 65 theorems) — Diagonal secondary-mode split and $E_3, E_4 \equiv 0 \pmod{8K}$.
12. **[`DiagonalEven.lean`](MultiplicationMagic/DiagonalEven.lean)** (1,992 lines, 55 theorems) — Master Theorem F (`sum_diag_even_mod8`, $\forall k \ge 7$).
13. **[`DiagSqDiff00.lean`](MultiplicationMagic/DiagSqDiff00.lean)** (2,029 lines, 40 theorems) — Master Theorem G Part A (`odd_sqdiff_00_div_8K`, $\forall k \ge 7$).
14. **[`DiagonalSqDiff.lean`](MultiplicationMagic/DiagonalSqDiff.lean)** (4,154 lines, 97 theorems) — $A_4$ sign cancellation, $P$-ratios, `pair_sq4_eq_uns2`, and `uns2_mid_zero`.
15. **[`DiagonalSqDiffBulk.lean`](MultiplicationMagic/DiagonalSqDiffBulk.lean)** (2,872 lines, 85 theorems) — $G_{16}$ quotient bijection, bulk involution symmetry, and Master Theorem G (`sum_diag_sq4_mod2`).
16. **[`UniversalLaw.lean`](MultiplicationMagic/UniversalLaw.lean)** (442 lines, 15 theorems) — `T4_total_exact_2adic` and $k \ge 7$ assembly.

### Gowers $U^3$, Closed-Form Single-Carry Laws, 3-Qubit Reduction, & Sharp $k \ge 6$ (5 Modules + Audit, 6,174 Lines)
17. **[`GowersU3.lean`](MultiplicationMagic/GowersU3.lean)** (384 lines, 7 theorems) — Exact $U^2$/$U^3$/$N_{\mathrm{odd}}$ bridge and `pauli4Sum_affine_bij`.
18. **[`AdditionCarry.lean`](MultiplicationMagic/AdditionCarry.lean)** (1,755 lines, 34 theorems) — Exact closed-form binary addition carry ($U^2$, $U^3$, $M_2 \to \log_2 5$, $v_2(N_{\mathrm{odd}}) = 4k+2$, and irreducible $g_k$).
19. **[`IrreducibleReduction.lean`](MultiplicationMagic/IrreducibleReduction.lean)** (1,010 lines, 20 theorems) — 3-qubit irreducible reduction $M_{k,b} \to h_k$, $h_4 \cong g_2$, $\mathrm{core}_5 \cong c_3$ via $\mathrm{AGL}_6(\mathbb{F}_2)$ (`column5_exact_magic_all_b`), and `universal_multiplication_magic_law_b_indep`.
20. **[`TransitionColumn.lean`](MultiplicationMagic/TransitionColumn.lean)** (2,095 lines, 69 theorems) — $\mathrm{RM}(1,3)$ self-duality, exact $256$-state spectral diagonalization over $\mathbb{Z}[1/105]$ (`carrySubSum_spectral`), exact $T_m$ closed form (`transition_column_pauli4_exact`), $2^{M_2(T_3)} = 2^8/25$, and $v_2(N_{\mathrm{odd}}(T_m^{\mathrm{red}})) = 4m+3$.
21. **[`BaseCaseK6.lean`](MultiplicationMagic/BaseCaseK6.lean)** (810 lines, 29 theorems) — Certified offset-`Nat` binary-tree FWHT (`NTree.fwht`), pure-kernel `h6_pauli4_exact` ($2^{15}/3{,}179$, 24s), and sharp $\forall k \ge 6$ theorems (`universal_irreducible_hFn_law_all_k6`, `universal_multiplication_magic_law_all_k6`).
22. **[`AxiomAudit.lean`](MultiplicationMagic/AxiomAudit.lean)** (120 lines) — Automated `#print axioms` audit across all 82 headline declarations.
