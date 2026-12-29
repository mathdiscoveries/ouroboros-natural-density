# Pure-Kernel Lean 4 Formalization of Natural Density 1 of Almost-Bounded Orbits for Classical Collatz (`3x + 1`)

**Author:** Tyler B. Hughes (AI systems generated and checked the Lean 4 proof and documentation).

**Review Status:** The Lean 4 kernel checks the formal statements in this library (`0 sorry`, `0 admit`, `0 native_decide`, standard Lean axioms only with zero custom/non-standard axioms); statement fidelity against the English claims was audited by AI systems, not by a human. **No human mathematician has yet refereed the proof.**

**Priority Notice:** No priority is claimed for the classical Collatz (`3x + 1`) natural-density-one statement in any form. The mathematical statement builds on Tao (2022), and fourteen 2026 preprints and public Lean/software releases listed below already claim or imply this statement (eleven claiming it directly — Mazur, Allikvere, Al-Jammas–Kolpakov–Luo, Nashida `22986671` and `22986678`, `fourier_wren` Paper 6, Parzy Part XI, `moreisee`, Petojević–Tamura, Chuhadar, and Pang — and three claiming stronger tail or fixed-threshold bounds that imply it — Leen, `fourier_wren` Paper 7, and Parzy Part XIV; we did not verify their proofs). This library provides a Lean 4 formalization accompanying the headline decimal last-digit Ouroboros result in `OuroborosNaturalDensity/`.

---

## Scope & Main Results

This library formalizes in Lean 4 (with Mathlib, pure-kernel only) that **almost all positive integers (in natural density) have almost-bounded classical Collatz (`3x + 1`) orbits**: for every function `f : ℕ → ℝ` with `f(n) → +∞`, the set `{n ≥ 1 : colMin n < f n}` has natural density `1` along all `N : ℕ`, where `colMin n := sInf {y | ∃ k, Tcl^[k] n = y}` (including `k = 0`) for the shortcut Collatz map `Tcl n := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`, and identically for `colMinRaw n` under the unaccelerated Collatz map `colRaw n := if n % 2 = 0 then n / 2 else 3 * n + 1`.

**What this does NOT prove:** As noted in Tao (2022) Remark 1.4 (`collatz.tex`, read directly), natural-density-one almost-boundedness for every divergent `f(n) → ∞` does **not** resolve the Collatz conjecture, which requires replacing `f(n) → ∞` by a fixed constant bound (e.g., `colMin n = 1`).

### Headline Theorems (`ClassicalNaturalDensity/ClassicalFourier.lean`)

1. **`ClassicalNaturalDensity.cl_all_orders_tagged_fourier_decay`** (`ClAllOrdersTaggedFourierDecay`):
   Unconditional all-orders finite tagged `3`-adic Fourier decay for classical `3x + 1`, proved via the exact length-2 offset-pair fiber contraction (`clPhiMod`), single-window contraction (`cl_many_large_prephases`), and lexicographic induction on `(a, m)`.
2. **`ClassicalNaturalDensity.classical_collatz_natural_density_one_of_tagged_decay`** (`ClassicalComparison.lean`):
   Stages 3–4 conditional natural-density-one theorem taking `hFourier : ClAllOrdersTaggedFourierDecay` as its sole hypothesis.
3. **`ClassicalNaturalDensity.classical_collatz_natural_density_one`**:
   Unconditional natural-density-one theorem for `colMin` along all `N : ℕ`:
   ```lean
   theorem classical_collatz_natural_density_one
       (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
       ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
         letI := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
         (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε
   ```
4. **`ClassicalNaturalDensity.classical_collatz_raw_natural_density_one`** and **`Filter.Tendsto` wrappers** (`classical_collatz_natural_density_tendsto_zero`, `classical_collatz_raw_natural_density_tendsto_zero`):
   Corollaries for the unaccelerated map `colRaw` (`colMinRaw n ≤ colMin n`) and `Filter.Tendsto ... Filter.atTop (nhds 0)`.

---

## Prior Work & Context

No priority is claimed for the Collatz natural-density-one statement; our contribution in this sibling library is a Lean 4 kernel-checked formalization alongside the headline decimal Ouroboros result. We did not verify the proofs of the fourteen 2026 preprints and public Lean/software releases listed below (eleven claiming the natural-density-one statement directly, plus three — Leen, `fourier_wren` Paper 7, and Parzy Part XIV — claiming stronger tail or fixed-threshold bounds that imply it).

- **T. Tao (2022),** *"Almost all orbits of the Collatz map attain almost bounded values"*, *Forum of Mathematics, Pi* **10**, e12 (arXiv `1909.03562`, `collatz.tex` read directly for Theorem 1.3 and Remarks 1.4, 1.16): proves almost-boundedness in **logarithmic density** (Theorem 1.3), discusses the joint fine-scale mixing route to **natural density** (Remark 1.16), and notes that almost-boundedness for divergent `f(n) → ∞` does not resolve the Collatz conjecture (Remark 1.4).
- **L. Mazur (2026-07-21, v2),** *"Natural-density almost-bounded Collatz orbits in logarithmic time"* (ProofAtlas PDF): claims natural-density-one almost-bounded Collatz orbits for every `f → ∞` in logarithmic time and reports Lean 4 checking of the claim chain (proof not verified here).
- **J. Allikvere (2026-07-22, v2),** Zenodo `10.5281/zenodo.21499244`: claims natural density one of almost-bounded orbits for `3x + 1` (proof not verified here).
- **H. Al-Jammas, A. Kolpakov, and Y. D. Luo (2026-08-13),** HAL `hal-05716421`: abstract claims natural-density almost-boundedness for every threshold tending to infinity (full text not read; proof not verified here).
- **H. Nashida (2026-09-27, r8),** Zenodo `10.5281/zenodo.22986671`: Corollary 1.2(ii) claims natural density one for every `f → ∞` with Lean theorem `Collatz.nd_density_one` (proof not verified here).
- **H. Nashida (2026-09-27, r5),** Zenodo `10.5281/zenodo.22986678`: Theorem 1.1 and Corollary 1.3(ii) claim natural density one for single-multiplier generalized Collatz maps with a Lean 4 formalization taking `MatveevHyp` as an explicit hypothesis (excludes the variable-multiplier decimal map; proof not verified here).
- **D. Leen (2026-10-09, v2),** Zenodo `10.5281/zenodo.23269488`: claims a quantitative natural-density tail bound for the Collatz orbit minimum implying the `f → ∞` statement (proof not verified here).
- **fourier_wren (2026-10-19 v1 / 2026-10-22 v3, Paper 6),** rStation: claims natural-density-one almost-boundedness for every `f → ∞` via a key renewal theorem using the irrationality of `log_2 3` (proof not verified here).
- **fourier_wren (2026-10-28 v3, Paper 7),** rStation: claims a uniform tail bound on `Syr_min(N)` implying the `f → ∞` statement (v3 credits Nashida `22986671`; proof not verified here).
- **B. Parzy (2026-11-22, Part XI),** Zenodo `10.5281/zenodo.24449651`: claims full natural density for `E_f` under `gcd(a_u, d) = 1` and contraction on average (`prod a_u < d^d`), covering compressed Collatz in Cor. 5.1 (proof not verified here).
- **B. Parzy (2026-11-28, Part XIV),** Zenodo `10.5281/zenodo.24628514`: Theorems 1.2–1.3 claim a stronger power-saving natural-density bound for orbits staying above a sufficiently large fixed threshold (under coprime multipliers, contraction on average `prod a_u < d^d`, `max a_u > d`, and a spectral condition `rho_K(s) < 1` for some `K ≥ 1` and `0 < s < s_crit`, claimed for the `3x + 1` shortcut map in Theorem 1.3 from a computer enumeration modulo `2^28`), which would imply both selected classical Collatz limits since every divergent `f → ∞` eventually exceeds any fixed threshold and raw orbits contain shortcut iterates (excludes the decimal last-digit map where `gcd(5, 10) ≠ 1`; proof not verified here).
- **moreisee (2026-11-26),** GitHub `moreisee/collatz-conjecture-lean`: posts Lean theorem `tao_remark_1_16_natural_density` (statement read; proof route not checked or verified here).
- **A. Petojević and S. Tamura (2026-11-29, v1),** `arXiv:2611.39424`: Corollary 12.27 claims natural density one for every `f → ∞` via coalescence and Tao's theorem (proof not verified here).
- **B. Chuhadar (2026-12-04 v1 `10.5281/zenodo.24836748`; 2026-12-07 v2 `10.5281/zenodo.24915806`),** Zenodo: posts a zero-Mathlib Lean 4.36.0 formalization claiming natural density one for almost-bounded Collatz orbits avoiding Baker's theorem (proof not verified here).
- **I. Pang (2026-12-07 v1.0.0 `10.5281/zenodo.24926984`; 2026-12-10 v1.1.0 `10.5281/zenodo.25018129`, registered 2026-12-09),** Zenodo: posts Lean 4 formalization `CollatzSynthesis.unconditional_collatz_natural_density_one` (statement read from Zenodo record; proof route not checked or verified here).

This library implements the classical Collatz case via all-orders finite tagged `3`-adic Fourier decay and one-sided strong-Markov comparison on harmonic windows, using the same four-stage framework adapted in `OuroborosNaturalDensity/` to the decimal last-digit map.

---

## Verification & Reproducibility

- **Files:** 19 modules under `ClassicalNaturalDensity/` + root `ClassicalNaturalDensity.lean` + `ClassicalNaturalDensity/Verify.lean` (**15,239 lines**: 14,972 in the 19 modules, 26 in the root file and 241 in `Verify.lean`; **204 direct `#print axioms` queries** in `ClassicalNaturalDensity/Verify.lean`, matching the same `204` classical entries in `OuroborosNaturalDensity/Verify.lean`; definitions such as `Tcl`, `colRaw`, and `colMin` enter the axiom audit transitively through the queried theorems).
- **Build and Lean kernel replay:**
  ```bash
  lake build ClassicalNaturalDensity
  lake env lean ClassicalNaturalDensity/Verify.lean
  lake env leanchecker --fresh ClassicalNaturalDensity
  ```
- **Axiom & kernel-replay audit:**
  - Every directly queried declaration depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or a subset thereof): `0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms (`ClassicalNaturalDensity/axioms.out`, SHA-256 `f09a7d9775cd67914770a00293633127ae7ca8a8e81ca4aedf89919b9f824945`).
  - Lean `v4.35.0` default-kernel `.olean` replay (`lake env leanchecker --fresh ClassicalNaturalDensity`): reported as exit `0`, `555.3s` in a private replay log omitted from the public export (commands, exit codes, and runtimes; without source-revision or build-artifact digest binding inside the log itself); the companion paper's public replay summary (at `https://mathdiscoveries.org/results/ouroboros-natural-density`, not bundled in this standalone Lean export) records only the completion flag (`local_build_replay: "local_build_completed"` with empty `checks: {}`), without individual commands, exit codes, or runtimes.
