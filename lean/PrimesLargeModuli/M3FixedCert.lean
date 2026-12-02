import Mathlib.Tactic

/-!
# M3FixedCert — Lean 4 Real-Algebraic & Rational Exponent Certificate for Milestone M3 Track 1 (`BR01`)

**Honest Boundary of This Formal Certificate**:
This file machine-checks (Lean 4 / Mathlib v4.20.0, 0 `sorry`, default heartbeats, standard axioms
`[propext, Classical.choice, Quot.sound]` only) the **real-algebraic/rational exponent inequalities,
strict-margin divisor ladders, and rational asymptotic lower density bounds** used in
`PROOF_M3_FIXED_10_19.md`. It does **not** formalize primes, arithmetic progressions, Siegel–Walfisz,
Kuznetsov/Pascadi spectral bounds, or Maynard I's analytic sieve decompositions — those analytic steps
are proved in `PROOF_M3_FIXED_10_19.md`.

Certified theorems (zero grid sampling — universal over all real parameters):
1. `m3_pascadi_prop12_1_algebra`:
   Exact algebraic implication from `(P1)–(P4)` (with `-480 * eps` on `(P3)–(P4)`!) to every branch of
   Pascadi `2505.00653` Prop. 3.7 (`Y = 1, Z = 1`, `θ_max ≤ 7/32`) inside Maynard I `Fixed.tex` §15
   achieving `target - 15 * eps` (strictly beating the `target - 14 * eps` requirement of `(1.5)`),
   plus the exact `N = 1/7` endpoint `361/672`.
2. `m3_smooth_core_pieces` & `m3_smooth_vbounds_pieces`:
   100% UNIVERSAL continuum proof (ALL real `ε ∈ (0, 1/50]`, ALL real `θ ∈ [1/2 - ε₁, 10/19 - ε]`,
   ALL real `N` in every range, with `ε₁ := ε / 1000` and `η_int := ε / 50000`, accommodating dyadic
   rescaling of `η := ε / 100000` after `ε ↦ ε/2`!) that EVERY exponent inequality of Maynard I §§7–20
   holds with greedy smooth splitting width `> 2 * η_int` (including exact `Fixed.tex` line 1113
   `7 q_z + 12 r_z < 4 - 19 ε₁`, line 1114 `q_z + ε₁ < N < 1 - 6 ε₁ - q_z`, line 3257 diagonal
   `θ < 1/2 - 4 ε₁ + N/2`, and line 5284 `< (1 - y₁)/3 - ε₁`).
3. `m3_kfactor_pinfree_q3`:
   Explicit pin-free zero-smoothness 3-factor family `Q_3^{fix}(x)` at `θ_0 = 0.5255 > 21/40 = 0.525`
   (`I₁ = [0.0062, 0.0078]`, `I₂ = [0.0450, 0.0470]`, `ε = 5×10⁻⁴`, `ε₁ = 5×10⁻⁷`, dyadic `ε_y ≤ 10⁻⁸`)
   universally across ALL `θ' ∈ [1/2 - 5×10⁻⁷, 0.5255 + 5×10⁻⁷]`, plus the exact rational asymptotic
   lower density bound `> 6 / 1000 = 0.60%`.
4. `m3_kfactor_strict_k3` & `m3_kfactor_strict_k4`:
   Universal strict-margin positive-width achievability across ALL real `ε` (with strict `<` margins,
   explicit `ε₁ > 0`, explicit prime-interval width `w > 0`, dyadic rescaling, AND ALL of `Prop 8.2`,
   `Prop 11.1`, `Prop 12.2` ladder, and `Upgraded Prop 12.1` over ALL `θ' ∈ [1/2 - ε₁, θ_0 + ε₁]`):
   - `k = 3`: `θ_0 = 81/154 - ε` for all `ε ∈ (0, 5×10⁻⁵]`;
   - `k = 4`: `θ_0 = 571/1085 - ε` for all `ε ∈ (0, 5×10⁻⁶]`.
-/

namespace M3FixedCert

/-- Exact algebraic implication from `(P1)–(P4)` (with `-480 * eps` on `(P3)–(P4)`) to all five branches
    of Pascadi `2505.00653` Prop. 3.7 (`Y = 1, Z = 1`, `θ_max ≤ 7/32`) inside Maynard I `Fixed.tex` §15
    (`Q = Q₁, R = Q₂`, squared target `2 + 2n - 3 q1`), achieving `target - 15 * eps` (`< target - 14 * eps`!),
    plus the exact `N = 1/7` endpoint `361/672`. -/
theorem m3_pascadi_prop12_1_algebra
    (n q1 q2 eps : ℝ)
    (hn : 0 < n) (heps : 0 < eps)
    (hP1 : 6 * n + 3 * q1 + 2 * q2 ≤ 2 - 15 * eps)
    (hP2 : 6 * n + 3 * q1 + 4 * q2 ≤ 3 - 15 * eps)
    (hP3 : 75 * n + 48 * q1 + 39 * q2 ≤ 32 - 480 * eps)
    (hP4 : 75 * n + 48 * q1 + 71 * q2 ≤ 48 - 480 * eps) :
    let R := q2
    let target := 2 + 2 * n - 3 * q1
    (4 * R + 6 * n - 1 ≤ target - 15 * eps) ∧
    (2 * R + 8 * n ≤ target - 15 * eps) ∧
    (4 * R + 8 * n - 1 ≤ target - 15 * eps) ∧
    ((7 / 32) * (2 * R - 6 * n) + (2 * R + 8 * n) ≤ target - 15 * eps) ∧
    ((7 / 32) * (2 * R - 6 * n) + (4 * R + 8 * n - 1) ≤ target - 15 * eps) ∧
    (target - 15 * eps < target - 14 * eps) ∧
    ((32 - 75 * (1 / 7 : ℝ) - 39 * (361 / 672)) / 9 = (75 * (1 / 7) + 71 * (361 / 672) - 48) / 23) := by
  intro R target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · dsimp [R, target]; linarith
  · dsimp [R, target]; linarith
  · dsimp [R, target]; linarith
  · dsimp [R, target]; linarith
  · dsimp [R, target]; linarith
  · linarith

/-- Universal continuum certificate — Part 1: Maynard I `Prop 8.2` (Zhang §17, exact line 1113 `< 4 - 19 e1`
    and line 1114 `q_z + e1 < n_val < 1 - 6 e1 - q_z`!), `Lemma 8.10` (`BasicTypeII`), `Prop 7.3` (§9 $J = 4, 5$),
    cutoff $y_1$ & `Lemma 10.4` (Type I with corrected $Q^{1/8}$), and `Prop 11.1` / `Lemma 20.7` ($\tau_3$,
    including exact line 5284 `< (1 - y1)/3 - e1` margin), all with greedy width `> 2 * eta_int` where
    `eta_int := ε / 50000` (absorbing dyadic rescaling `1.01 * (ε/100000) < 2 * eta_int` even after `ε ↦ ε/2`!). -/
theorem m3_smooth_core_pieces
    (ε θ : ℝ)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 50)
    (hθ_lo : 1 / 2 - ε / 1000 ≤ θ) (hθ_hi : θ ≤ 10 / 19 - ε) :
    let e1 := ε / 1000
    let eta_int := ε / 50000
    let y1 := 1 - (15 / 8) * θ - 20 * e1
    let az_lo := max 0 (2 * θ - 1 + 16 * e1)
    let az_hi := (4 - 7 * θ - 20 * e1) / 5
    let b_lo := max 0 (3 / 7 + e1 - (2 - 3 * θ - y1 - 15 * e1))
    let b_hi := 2 * ((2 - 3 * θ - y1 - 15 * e1) - (y1 + (5 / 2) * θ - 1 + 15 * e1))
    -- (1) Prop 8.2 (Zhang, §17, exact line 1113 & 1114 margins):
    (az_lo + 4 * eta_int < az_hi ∧ az_hi ≤ θ) ∧
    (∀ a_z n_val : ℝ, az_lo ≤ a_z → a_z ≤ az_hi →
      1 - θ - e1 ≤ n_val → n_val ≤ θ + e1 →
      let q_z := θ - a_z
      let r_z := a_z
      7 * q_z + 12 * r_z < 4 - 19 * e1 ∧
      q_z + e1 < n_val ∧ n_val < 1 - 6 * e1 - q_z ∧
      n_val + q_z < 1 - 4 * e1 ∧
      n_val + (5 / 2) * q_z + 3 * r_z < 2 - 4 * e1 ∧
      2 * n_val + q_z + r_z < 2 - 4 * e1) ∧
    -- (2) Lemma 8.10 (BasicTypeII) & Prop 7.3 (§9 J=4,5):
    (θ < 127 / 224 - 10 * e1 ∧
     θ + 3 * e1 < 4 / 7 ∧
     θ + 3 / 7 + 3 * e1 < 1 ∧
     θ / 7 + 3 / 5 < 153 / 224 - 10 * e1 ∧
     θ + 17 / 14 + e1 < 57 / 32 - 10 * e1 ∧
     θ + 2 / 5 < 1 - 2 * e1 ∧
     θ + 4 / 3 - 2 / 21 < 57 / 32 - 10 * e1) ∧
    -- (3) Cutoff `y1 > 2*e1` & Lemma 10.4 (Type I with corrected `Q^{1/8}`):
    (2 * e1 < y1 ∧
     θ + (3 / 7 + e1 + y1) < 1 - e1 ∧
     4 * (1 / 4 + e1) + θ + (3 / 7 + e1 + y1) < 2 - e1 ∧
     2 * (1 / 4 + e1) + 2 * θ + (3 / 7 + e1 + y1) < 2 - e1) ∧
    -- (4) Prop 11.1 / Lemma 20.7 (`τ₃`, 2 factorizations `(Q,1)` and `(Q/R, R)`):
    (y1 + (5 / 2) * θ - 1 + 15 * e1 < (1 - y1) / 3 - e1 ∧
     b_lo + 4 * eta_int < b_hi ∧ b_hi ≤ θ) := by
  intro e1 eta_int y1 az_lo az_hi b_lo b_hi
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · dsimp [az_lo, az_hi, eta_int, e1]
    have : max 0 (2 * θ - 1 + 16 * (ε / 1000)) < (4 - 7 * θ - 20 * (ε / 1000)) / 5 - 4 * (ε / 50000) := by
      apply max_lt <;> linarith
    linarith
  · dsimp [az_hi, e1]; linarith
  · intro a_z n_val ha_lo ha_hi hn_lo hn_hi q_z r_z
    have h0 : 0 ≤ a_z := le_trans (le_max_left _ _) ha_lo
    have h2 : 2 * θ - 1 + 16 * e1 ≤ a_z := le_trans (le_max_right _ _) ha_lo
    dsimp [az_hi] at ha_hi
    dsimp [q_z, r_z, e1] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · dsimp [e1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · dsimp [y1, e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · dsimp [y1, e1]; linarith
  · dsimp [b_lo, b_hi, y1, eta_int, e1]
    have : max 0 (3 / 7 + ε / 1000 - (2 - 3 * θ - (1 - 15 / 8 * θ - 20 * (ε / 1000)) - 15 * (ε / 1000))) <
           2 * (2 - 3 * θ - (1 - 15 / 8 * θ - 20 * (ε / 1000)) - 15 * (ε / 1000) -
                (1 - 15 / 8 * θ - 20 * (ε / 1000) + 5 / 2 * θ - 1 + 15 * (ε / 1000))) - 4 * (ε / 50000) := by
      apply max_lt <;> linarith
    linarith
  · dsimp [b_hi, y1, e1]; linarith

/-- Universal continuum certificate — Part 2: `Prop 10.1` (`VBounds`) via Upgraded `Prop 12.1`
    (with `-480 * e1` on `(P3)–(P4)`!) on `N ∈ [max y1 (2θ - 1 + 9e1), 1/7 + 10e1]`
    and `Prop 12.2` (`SmallDivisor`) on `N ∈ [y1, 2θ - 1 + 9e1]`, both with greedy width `> 4 * eta_int`! -/
theorem m3_smooth_vbounds_pieces
    (ε θ : ℝ)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 50)
    (hθ_lo : 1 / 2 - ε / 1000 ≤ θ) (hθ_hi : θ ≤ 10 / 19 - ε) :
    let e1 := ε / 1000
    let eta_int := ε / 50000
    let y1 := 1 - (15 / 8) * θ - 20 * e1
    -- (5) Upgraded Prop 12.1 (`P1`–`P4` with `-480*e1` + diagonal `eq:FouvryCond2` + dispersion + `H₁ < 1` + `Simplification`):
    (∀ N : ℝ, y1 ≤ N → 2 * θ - 1 + 9 * e1 ≤ N → N ≤ 1 / 7 + 10 * e1 →
      let lo_a := max 0 (max (6 * N + 4 * θ - 3 + 15 * e1) ((75 * N + 71 * θ - 48 + 480 * e1) / 23))
      let hi_a := min (N - e1) (min θ (min (2 - 15 * e1 - 6 * N - 2 * θ) ((32 - 480 * e1 - 75 * N - 39 * θ) / 9)))
      lo_a + 4 * eta_int < hi_a ∧ θ < 1 / 2 - 4 * e1 + N / 2 ∧
      N + θ < 1 - e1 ∧ θ < 2 / 3 ∧ 2 * θ + N < 2 - 2 * e1) ∧
    -- (6) Prop 12.2 (`SmallDivisor` swapped + `H₁ < 1` + `Simplification`):
    (∀ N : ℝ, y1 ≤ N → N ≤ 2 * θ - 1 + 9 * e1 →
      let lo_a := max 0 (2 * θ - 1 - N + 7 * e1)
      let hi_a := min θ (4 - 13 * e1 - 6 * N - 7 * θ)
      lo_a + 4 * eta_int < hi_a ∧ N + θ < 1 - e1 ∧ θ < 2 / 3 ∧ 2 * θ + N < 2 - 2 * e1) := by
  intro e1 eta_int y1
  constructor
  · intro N hNy hNd hNhi lo_a hi_a
    dsimp [y1, e1] at hNy hNd hNhi
    have hlo_lt_hi : lo_a + 4 * eta_int < hi_a := by
      dsimp [lo_a, hi_a, eta_int, e1]
      apply lt_min
      · have : max 0 (max (6 * N + 4 * θ - 3 + 15 * (ε / 1000))
                           ((75 * N + 71 * θ - 48 + 480 * (ε / 1000)) / 23)) <
               (N - ε / 1000) - 4 * (ε / 50000) := by
          apply max_lt <;> [linarith; apply max_lt <;> linarith]
        linarith
      · apply lt_min
        · have : max 0 (max (6 * N + 4 * θ - 3 + 15 * (ε / 1000))
                             ((75 * N + 71 * θ - 48 + 480 * (ε / 1000)) / 23)) <
                 θ - 4 * (ε / 50000) := by
            apply max_lt <;> [linarith; apply max_lt <;> linarith]
          linarith
        · apply lt_min
          · have : max 0 (max (6 * N + 4 * θ - 3 + 15 * (ε / 1000))
                               ((75 * N + 71 * θ - 48 + 480 * (ε / 1000)) / 23)) <
                   (2 - 15 * (ε / 1000) - 6 * N - 2 * θ) - 4 * (ε / 50000) := by
              apply max_lt <;> [linarith; apply max_lt <;> linarith]
            linarith
          · have : max 0 (max (6 * N + 4 * θ - 3 + 15 * (ε / 1000))
                               ((75 * N + 71 * θ - 48 + 480 * (ε / 1000)) / 23)) <
                   (32 - 480 * (ε / 1000) - 75 * N - 39 * θ) / 9 - 4 * (ε / 50000) := by
              apply max_lt <;> [linarith; apply max_lt <;> linarith]
            linarith
    refine ⟨hlo_lt_hi, ?_, ?_, ?_, ?_⟩
    · dsimp [e1]; linarith
    · dsimp [e1]; linarith
    · linarith
    · dsimp [e1]; linarith
  · intro N hNy hNd lo_a hi_a
    dsimp [y1, e1] at hNy hNd
    have hlo_lt_hi : lo_a + 4 * eta_int < hi_a := by
      dsimp [lo_a, hi_a, eta_int, e1]
      apply lt_min
      · have : max 0 (2 * θ - 1 - N + 7 * (ε / 1000)) < θ - 4 * (ε / 50000) := by
          apply max_lt <;> linarith
        linarith
      · have : max 0 (2 * θ - 1 - N + 7 * (ε / 1000)) <
               (4 - 13 * (ε / 1000) - 6 * N - 7 * θ) - 4 * (ε / 50000) := by
          apply max_lt <;> linarith
        linarith
    refine ⟨hlo_lt_hi, ?_, ?_, ?_⟩
    · dsimp [e1]; linarith
    · linarith
    · dsimp [e1]; linarith

/-- Explicit Pin-Free Zero-Smoothness 3-Factor Family `Q_3^{fix}(x)` at `θ_0 = 0.5255 > 21/40 = 0.525`
    (`I₁ = [0.0062, 0.0078]`, `I₂ = [0.0450, 0.0470]`, `ε = 5×10⁻⁴`, `e1 = 5×10⁻⁷`, dyadic `ε_y ≤ 10⁻⁸`)
    universally across ALL `θ' ∈ [1/2 - 5×10⁻⁷, 0.5255 + 5×10⁻⁷]` (embedding directly into
    `m3_smooth_core_pieces (ε := 5/10000)`!), plus exact rational asymptotic lower density `> 6/1000 = 0.60%`. -/
theorem m3_kfactor_pinfree_q3 :
    (∀ θ' b1 b2 : ℝ,
      1 / 2 - 5 / 10000000 ≤ θ' → θ' ≤ 5255 / 10000 + 5 / 10000000 →
      62 / 10000 ≤ b1 → b1 ≤ 7801 / 1000000 →
      450 / 10000 ≤ b2 → b2 ≤ 4701 / 100000 →
      let e1 : ℝ := 5 / 10000000
      let y1 := 1 - (15 / 8) * θ' - 20 * e1
      let dZ := b1 + b2
      -- Direct embedding into `m3_smooth_core_pieces` at `ε = 5/10000`:
      (θ' ≤ 10 / 19 - 5 / 10000) ∧
      -- Zhang Prop 8.2 (strictly inside `[az_lo, az_hi]` with `-20 * e1`):
      (2 * θ' - 1 + 16 * e1 < dZ ∧ dZ < (4 - 7 * θ' - 20 * e1) / 5) ∧
      -- Prop 11.1 (τ₃):
      (3 / 7 + e1 - (2 - 3 * θ' - y1 - 15 * e1) < dZ ∧
       dZ < 2 * ((2 - 3 * θ' - y1 - 15 * e1) - (y1 + (5 / 2) * θ' - 1 + 15 * e1))) ∧
      -- Prop 12.2 2-step ladder (`b2` covers `[y1, N1]`, `b1` covers `[N1, 2θ'-1+9e1]`):
      (2 * θ' - 1 - b2 + 7 * e1 < y1 ∧
       2 * θ' - 1 - b1 + 7 * e1 < (4 - 13 * e1 - 7 * θ' - b2) / 6 ∧
       2 * θ' - 1 + 9 * e1 < (4 - 13 * e1 - 7 * θ' - b1) / 6 ∧
       (2 * θ' - 1 + 9 * e1) + θ' < 1 - e1 ∧ 2 * θ' + (2 * θ' - 1 + 9 * e1) < 2 - 2 * e1) ∧
      -- Upgraded Prop 12.1 (`-480 * e1`!) on `[2θ'-1+9e1, 1/10]` (`a = 0`) AND `[1/10, 1/7+10e1]` (`a = dZ`):
      (∀ N : ℝ, 2 * θ' - 1 + 9 * e1 ≤ N → N ≤ 1 / 10 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' < 2 - 15 * e1 ∧ 6 * N + 4 * θ' < 3 - 15 * e1 ∧
        75 * N + 39 * θ' < 32 - 480 * e1 ∧ 75 * N + 71 * θ' < 48 - 480 * e1) ∧
      (∀ N : ℝ, 1 / 10 ≤ N → N ≤ 1 / 7 + 10 * e1 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ dZ < N - e1 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' + dZ < 2 - 15 * e1 ∧ 6 * N + 4 * θ' - dZ < 3 - 15 * e1 ∧
        75 * N + 39 * θ' + 9 * dZ < 32 - 480 * e1 ∧ 75 * N + 71 * θ' - 23 * dZ < 48 - 480 * e1)) ∧
    -- Exact rational asymptotic lower density bound for `Q_3^{fix}(x)` (`> 6/1000 = 0.60%`):
    (((1 : ℝ) - ((78 / 10000 - 62 / 10000) / (62 / 10000) + (470 / 10000 - 450 / 10000) / (450 / 10000))) *
     ((78 / 10000 - 62 / 10000) / (78 / 10000)) * ((470 / 10000 - 450 / 10000) / (470 / 10000)) >
     6 / 1000) := by
  refine ⟨?_, by norm_num⟩
  intro θ' b1 b2 hθlo hθhi hb1lo hb1hi hb2lo hb2hi e1 y1 dZ
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith
  · dsimp [dZ, e1]; linarith
  · dsimp [dZ, e1]; linarith
  · dsimp [dZ, y1, e1]; linarith
  · dsimp [dZ, y1, e1]; linarith
  · dsimp [y1, e1]; linarith
  · dsimp [e1]; linarith
  · dsimp [e1]; linarith
  · dsimp [e1]; linarith
  · dsimp [e1]; linarith
  · intro N hNlo hNhi
    dsimp [e1] at *; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro N hNlo hNhi
    dsimp [dZ, e1] at *; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Universal STRICT-MARGIN positive-width achievability for `k = 3` (`81/154 - ε`, all `ε ∈ (0, 5×10⁻⁵]`),
    with arithmetic identities for `θ_2, θ_3, θ_4`, explicit `e1 > 0`, positive interval width `w > 0`,
    dyadic padding `2 * w`, and STRICT `<` inequalities across ALL `θ' ∈ [1/2 - e1, θ₀ + e1]`
    for Zhang `Prop 8.2`, `Prop 11.1`, `Prop 12.2` 2-step ladder, AND `Upgraded Prop 12.1` (`-480 * e1`)! -/
theorem m3_kfactor_strict_k3 :
    ((10 * (1 : ℝ) + 1) / (19 * 1 + 2) = 11 / 21 ∧
     (10 * (8 : ℝ) + 1) / (19 * 8 + 2) = 81 / 154 ∧
     (10 * (57 : ℝ) + 1) / (19 * 57 + 2) = 571 / 1085 ∧
     (21 / 40 : ℝ) < 81 / 154 ∧ (81 / 154 : ℝ) < 571 / 1085 ∧ (571 / 1085 : ℝ) < 10 / 19) ∧
    (∀ ε θ' b1 b2 : ℝ,
      0 < ε → ε ≤ 1 / 20000 →
      let θ₀ := 81 / 154 - ε
      let e1 := ε / 10000
      let w := ε / 2000
      let g₀ := 10 - 19 * θ₀
      1 / 2 - e1 ≤ θ' → θ' ≤ θ₀ + e1 →
      g₀ - 100 * e1 - 2 * w ≤ b1 → b1 ≤ g₀ - 100 * e1 →
      7 * g₀ - 800 * e1 - 2 * w ≤ b2 → b2 ≤ 7 * g₀ - 800 * e1 →
      let y1 := 1 - (15 / 8) * θ' - 20 * e1
      let dZ := b1 + b2
      (θ' ≤ 10 / 19 - ε / 10) ∧
      (0 < b1 ∧ b1 + 1 / 1000 < b2) ∧
      (2 * θ' - 1 + 16 * e1 < dZ ∧ dZ < (4 - 7 * θ' - 20 * e1) / 5) ∧
      (3 / 7 + e1 - (2 - 3 * θ' - y1 - 15 * e1) < dZ ∧
       dZ < 2 * ((2 - 3 * θ' - y1 - 15 * e1) - (y1 + (5 / 2) * θ' - 1 + 15 * e1))) ∧
      (2 * θ' - 1 - b2 + 7 * e1 < y1 ∧
       2 * θ' - 1 - b1 + 7 * e1 < (4 - 13 * e1 - 7 * θ' - b2) / 6 ∧
       2 * θ' - 1 + 9 * e1 < (4 - 13 * e1 - 7 * θ' - b1) / 6) ∧
      (∀ N : ℝ, 2 * θ' - 1 + 9 * e1 ≤ N → N ≤ 1 / 10 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' < 2 - 15 * e1 ∧ 6 * N + 4 * θ' < 3 - 15 * e1 ∧
        75 * N + 39 * θ' < 32 - 480 * e1 ∧ 75 * N + 71 * θ' < 48 - 480 * e1) ∧
      (∀ N : ℝ, 1 / 10 ≤ N → N ≤ 1 / 7 + 10 * e1 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ dZ < N - e1 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' + dZ < 2 - 15 * e1 ∧ 6 * N + 4 * θ' - dZ < 3 - 15 * e1 ∧
        75 * N + 39 * θ' + 9 * dZ < 32 - 480 * e1 ∧ 75 * N + 71 * θ' - 23 * dZ < 48 - 480 * e1)) := by
  refine ⟨by norm_num, ?_⟩
  intro ε θ' b1 b2 hε0 hεhi θ₀ e1 w g₀ hθlo hθhi hb1lo hb1hi hb2lo hb2hi y1 dZ
  dsimp [θ₀, e1, w, g₀, y1, dZ] at *
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · intro N hNlo hNhi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro N hNlo hNhi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Universal STRICT-MARGIN positive-width achievability for `k = 4` (`571/1085 - ε`, all `ε ∈ (0, 5×10⁻⁶]`),
    Part 1: embedding, disjointness, Zhang `Prop 8.2`, `Prop 11.1`, and strict 4-step `Prop 12.2` ladder! -/
theorem m3_kfactor_strict_k4_ladder :
    ∀ ε θ' b1 b2 b3 : ℝ,
      0 < ε → ε ≤ 1 / 200000 →
      let θ₀ := 571 / 1085 - ε
      let e1 := ε / 10000
      let w := ε / 2000
      let g₀ := 10 - 19 * θ₀
      1 / 2 - e1 ≤ θ' → θ' ≤ θ₀ + e1 →
      g₀ - 100 * e1 - 2 * w ≤ b1 → b1 ≤ g₀ - 100 * e1 →
      7 * g₀ - 800 * e1 - 2 * w ≤ b2 → b2 ≤ 7 * g₀ - 800 * e1 →
      49 * g₀ - 6000 * e1 - 2 * w ≤ b3 → b3 ≤ 49 * g₀ - 6000 * e1 →
      let y1 := 1 - (15 / 8) * θ' - 20 * e1
      let dZ := b1 + b2 + b3
      (θ' ≤ 10 / 19 - ε / 10) ∧
      (0 < b1 ∧ b1 + 1 / 1000 < b2 ∧ b2 + 1 / 1000 < b3) ∧
      (2 * θ' - 1 + 16 * e1 < dZ ∧ dZ < (4 - 7 * θ' - 20 * e1) / 5) ∧
      (3 / 7 + e1 - (2 - 3 * θ' - y1 - 15 * e1) < dZ ∧
       dZ < 2 * ((2 - 3 * θ' - y1 - 15 * e1) - (y1 + (5 / 2) * θ' - 1 + 15 * e1))) ∧
      (2 * θ' - 1 - b3 + 7 * e1 < y1 ∧
       2 * θ' - 1 - (b1 + b2) + 7 * e1 < (4 - 13 * e1 - 7 * θ' - b3) / 6 ∧
       2 * θ' - 1 - b2 + 7 * e1 < (4 - 13 * e1 - 7 * θ' - (b1 + b2)) / 6 ∧
       2 * θ' - 1 - b1 + 7 * e1 < (4 - 13 * e1 - 7 * θ' - b2) / 6 ∧
       2 * θ' - 1 + 9 * e1 < (4 - 13 * e1 - 7 * θ' - b1) / 6) := by
  intro ε θ' b1 b2 b3 hε0 hεhi θ₀ e1 w g₀ hθlo hθhi hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi y1 dZ
  dsimp [θ₀, e1, w, g₀, y1, dZ] at *
  refine ⟨by linarith, ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Universal STRICT-MARGIN positive-width achievability for `k = 4` (`571/1085 - ε`, all `ε ∈ (0, 5×10⁻⁶]`),
    Part 2: strict Upgraded `Prop 12.1` (`-480 * e1`) across `[2θ'-1+9e1, 1/10]` (`a = 0`) and `[1/10, 1/7+10e1]` (`a = dZ`)! -/
theorem m3_kfactor_strict_k4_prop12_1 :
    ∀ ε θ' b1 b2 b3 : ℝ,
      0 < ε → ε ≤ 1 / 200000 →
      let θ₀ := 571 / 1085 - ε
      let e1 := ε / 10000
      let w := ε / 2000
      let g₀ := 10 - 19 * θ₀
      1 / 2 - e1 ≤ θ' → θ' ≤ θ₀ + e1 →
      g₀ - 100 * e1 - 2 * w ≤ b1 → b1 ≤ g₀ - 100 * e1 →
      7 * g₀ - 800 * e1 - 2 * w ≤ b2 → b2 ≤ 7 * g₀ - 800 * e1 →
      49 * g₀ - 6000 * e1 - 2 * w ≤ b3 → b3 ≤ 49 * g₀ - 6000 * e1 →
      let dZ := b1 + b2 + b3
      (∀ N : ℝ, 2 * θ' - 1 + 9 * e1 ≤ N → N ≤ 1 / 10 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' < 2 - 15 * e1 ∧ 6 * N + 4 * θ' < 3 - 15 * e1 ∧
        75 * N + 39 * θ' < 32 - 480 * e1 ∧ 75 * N + 71 * θ' < 48 - 480 * e1) ∧
      (∀ N : ℝ, 1 / 10 ≤ N → N ≤ 1 / 7 + 10 * e1 →
        θ' < 1 / 2 - 4 * e1 + N / 2 ∧ dZ < N - e1 ∧ N + θ' < 1 - e1 ∧ 2 * θ' + N < 2 - 2 * e1 ∧
        6 * N + 2 * θ' + dZ < 2 - 15 * e1 ∧ 6 * N + 4 * θ' - dZ < 3 - 15 * e1 ∧
        75 * N + 39 * θ' + 9 * dZ < 32 - 480 * e1 ∧ 75 * N + 71 * θ' - 23 * dZ < 48 - 480 * e1) := by
  intro ε θ' b1 b2 b3 hε0 hεhi θ₀ e1 w g₀ hθlo hθhi hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi dZ
  dsimp [θ₀, e1, w, g₀, dZ] at *
  constructor
  · intro N hNlo hNhi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro N hNlo hNhi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end M3FixedCert

