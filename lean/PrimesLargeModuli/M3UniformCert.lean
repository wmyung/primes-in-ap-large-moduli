import Mathlib.Tactic

/-!
# M3UniformCert (V2) — 100% Self-Contained Lean 4 Real-Algebraic & Rational Exponent Certificate
for Milestone M3 Track 2 (`BR03 × BR02 × A024`)

**Honest Boundary of This Formal Certificate**:
This file machine-checks (Lean 4 / Mathlib v4.20.0, 0 `sorry`, 0 warnings, default heartbeats, standard
axioms `[propext, Classical.choice, Quot.sound]` only) EVERY real-algebraic/rational exponent inequality,
8D/7D GCD polytope ratio, Heath–Brown collapse/classification theorem (`K = 5` and `K = 10`), continuum
Two-Phase `BR02` bound, exact `Σ₂` Weil saving, and exact rational asymptotic lower density / pure-5-prime
PNT coefficient bound used in `PROOF_M3_UNIFORM_2D_QA.md` (ZERO external dependency on Rung 1 / Rung 2!).
Analytic Fourier, Cauchy–Schwarz, Poisson, exact inclusion-exclusion, Bombieri–Weil, and sieve reductions
are proved completely inline in `PROOF_M3_UNIFORM_2D_QA.md`.

Certified theorems (zero grid sampling — universal over all real parameters):
1. `m3_br03_diag_and_deg`:
   `Diag1+` (Terms 1–4), `Diag2+` (Terms 5–7 + `r + s < n`), `BR03` `Diag` (`m = 0`), and all 4
   degenerate terms (`Deg14a–15b`) universally across the 8D polytope for ALL real `δ ≥ -ε/100`.
2. `m3_br03_offdiag_r1` & `m3_br03_offdiag_r2`:
   ALL 24 off-diagonal `BR03` branches (`{S1, N/q0, (N/q0)^2/S1} × {P1, P2, P3, P4}` in BOTH Regime R1
   `D3 ≤ s1` and Regime R2 `D3 ≥ s1`) universally across the 8D polytope for ALL real `δ ≥ -ε/100`.
3. `m3_secondprop_plus_all_ratios`:
   ALL 17 analytic ratios of 3-factor `SecondProp+` (`Corollary 1.1` in `PROOF_M3_UNIFORM_2D_QA.md`)
   universally across the 7D GCD polytope for ALL real `δ ≥ -ε/100`.
4. `m3_br03_smooth_continuum_delta1e3`:
   Universal continuum smooth Type II covering at `δ₀ = 10⁻³` (`θ = 0.501`, `η₀ = 6×10⁻⁵`, dyadic padded
   `δ' ∈ [-10⁻⁷, 1.001×10⁻³]`, `η' = 6.1×10⁻⁵`, `ε = 10⁻⁵`) covering ALL `ν ∈ [0.295, 0.4968]`.
5. `m3_hb_collapse_zero_typeIII`:
   Zero-Type-III Heath–Brown `K = 5` collapse theorem (`L = 0.295`, `U ∈ [0.4968, 1/2)`, `δ' ≤ 1.001×10⁻³`):
   for every `r ≤ 4` escaping Type I₁ and greedy Type II, `b₁ ∈ [U, 1/2 + δ']` (`High`) OR
   `b₁ ∈ [U/2, 1 - 3U/2] ⊂ [0.2484, 0.2548]` (`Quarter`).
6. `m3_hb_k10_five_boxes`:
   Complete Heath–Brown `K = 10` five-box classification (`L ≤ 0.353`, `0.4993 ≤ U < 1/2`, `δ ≤ 2.1×10⁻⁴`,
   `M3 ≥ 0.164`), covering BOTH pin-free `m = 5` Families A & B with zero external dependency.
7. `m3_smooth_delta1e3_part2_continuum`:
   Universal continuum `BR02` proof across ALL real `ν, δ', Mrem` on `High` (`ν ∈ [0.4968, 0.50101]`,
   `s₁ = 1, s₂ = 0`, exact `Σ₂` Weil saving `< -1/5`) and `Quarter` (`ν ∈ [0.2484, 0.2548]`, `s₁ = 2, s₂ ∈ {0, 1}`).
8. `m3_m5_pinfree_families_and_density`:
   Dyadic-rescaled Part I 4-step ladder, `m3_hb_k10_five_boxes` hypothesis containment, `4C` via `BR02`
   (`s₁ = 1, s₂ = 0`) + exact `Σ₂` Weil saving, exact rational asymptotic lower densities, pure-5-prime
   PNT coefficients, AND balanced `m = 3` `τ₄` lower density (`> 1.55 × 10⁻⁵`).
-/

namespace M3UniformCert

/-- Theorem M3-B1 (`BR03`) Part 1: Regime A (`Diag1+` Terms 1–4), Regime B (`Diag2+` Terms 5–7 + `r + s < n`),
    `BR03` diagonal (`m = 0`), and all 4 degenerate terms (`Deg14a–15b`) across the ENTIRE 8D polytope. -/
theorem m3_br03_diag_and_deg
    (qa qb r s n δ ε t0 t1 t2 e1 s1 rp : ℝ)
    (hε : 0 < ε) (hδ : -ε / 100 ≤ δ) (hr : 0 < r)
    (hsum : qa + qb + r + s = 1 / 2 + δ)
    (hn_lo : qa + qb + 2 * δ + 5 * ε ≤ n)
    (hn_hi : n ≤ 1 / 2 - r - 3 * δ - 5 * ε)
    (hP1 : qa + (3 / 4) * qb ≥ 1 / 4 + (5 / 2) * s + (1 / 2) * δ + 12 * ε)
    (hP2 : qb ≥ 12 * s - 8 * δ + 12 * ε)
    (ht0_lo : 0 ≤ t0)
    (ht2_lo : 0 ≤ t2) (ht2_hi : t2 ≤ t1) (ht1_hi : t1 ≤ r + s - t0)
    (he1s1 : e1 + s1 = t1) (he1_lo : 0 ≤ e1) (hs1_hi : s1 ≤ s)
    (hrp_r : rp ≤ r) :
    let q := qa + qb
    (6 * δ + 10 * ε ≤ s ∧ r + s < n) ∧
    (n + 3 * q + t0 + t1 + 2 * t2 + rp - 2 ≤ -ε ∧
     2 * n + 2 * q + t1 + t2 + rp - 2 ≤ -ε ∧
     2 * q + t1 + rp - 1 ≤ -ε ∧
     n + q + t1 + rp - 1 - t0 - t2 ≤ -ε) ∧
    (n + 3 * q + s1 + 2 * t2 + 2 * rp - 2 - t0 ≤ -3 * ε ∧
     2 * n + 4 * q + 2 * t1 + 2 * t2 + 2 * rp - 3 ≤ -3 * ε ∧
     6 * q + 2 * t0 + 2 * t1 + 2 * t2 + s1 + 2 * rp - 3 ≤ -3 * ε) ∧
    ((7 * q - 4) + 3 * t0 + 2 * t1 + 4 * t2 + 2 * s1 + 2 * rp + (4 * n - 3 * q - (1 / 2) * qb - (7 / 2) * t0) ≤ -3 * ε) ∧
    ((11 / 2) * q - 3 + (3 / 2) * t0 + 2 * t1 + (7 / 2) * t2 - e1 + s1 + 2 * rp ≤ -3 * ε ∧
     (11 / 2) * q - 3 + (3 / 2) * t0 + 2 * t1 + (5 / 2) * t2 + s1 + 2 * rp ≤ -3 * ε ∧
     (9 / 2) * q + n - 3 + (1 / 2) * t0 + 2 * t1 + 2 * t2 - e1 + s1 + 2 * rp ≤ -3 * ε ∧
     (9 / 2) * q + n - 3 + (1 / 2) * t0 + 2 * t1 + t2 + s1 + 2 * rp ≤ -3 * ε) := by
  intro q
  dsimp [q]
  refine ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          by linarith,
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Theorem M3-B1 (`BR03`) Part 2: ALL 12 off-diagonal branches (`{S1, N/q0, (N/q0)^2/S1} × {P1, P2, P3, P4}`)
    in Regime R1 (`D3 ≤ s1`, outer saving `sav = D3`) universally across the 8D polytope (all `≤ -3ε`).
    (Note: `D3 ≤ s1` and `D3 ≤ t2` are not even needed because `D3` enters with net non-positive coefficient.) -/
theorem m3_br03_offdiag_r1
    (qa qb r s n δ ε t0 t1 t2 s1 rp D2 D3 : ℝ)
    (hε : 0 < ε) (hδ : -ε / 100 ≤ δ) (hr : 0 < r)
    (hsum : qa + qb + r + s = 1 / 2 + δ)
    (hn_hi : n ≤ 1 / 2 - r - 3 * δ - 5 * ε)
    (hP1 : qa + (3 / 4) * qb ≥ 1 / 4 + (5 / 2) * s + (1 / 2) * δ + 12 * ε)
    (hP2 : qb ≥ 12 * s - 8 * δ + 12 * ε)
    (ht0_lo : 0 ≤ t0) (ht2_hi : t2 ≤ t1) (ht1_hi : t1 ≤ r + s - t0)
    (hs1_hi : s1 ≤ s) (hrp_r : rp ≤ r)
    (hD2_lo : 0 ≤ D2) (hD2_hi : D2 ≤ D3) :
    let q := qa + qb
    let base := (7 * q - 4) + 3 * t0 + 2 * t1 + 4 * t2 + 2 * s1 + 2 * rp - D3 +
                (1 / 2) * (4 * n - 3 * q + (1 / 2) * qb - (5 / 2) * t0)
    let Sa := (1 / 2) * s1
    let Sb := (1 / 2) * (n - q - t0)
    let Sc := (n - q - t0) - (1 / 2) * s1
    let P1 := (1 / 2) * (t2 - (1 / 2) * D2 - (1 / 2) * D3)
    let P2 := (1 / 2) * (n - q - t0 + qa + (1 / 2) * D2 - (1 / 2) * D3)
    let P3 := (1 / 2) * (n - q - t0 - (1 / 2) * D2 + (1 / 2) * D3)
    let P4 := (1 / 2) * (2 * (n - q - t0) + qa - t2 + (1 / 2) * D2 + (1 / 2) * D3)
    (base + Sa + P1 ≤ -3 * ε ∧ base + Sb + P1 ≤ -3 * ε ∧ base + Sc + P1 ≤ -3 * ε) ∧
    (base + Sa + P2 ≤ -3 * ε ∧ base + Sb + P2 ≤ -3 * ε ∧ base + Sc + P2 ≤ -3 * ε) ∧
    (base + Sa + P3 ≤ -3 * ε ∧ base + Sb + P3 ≤ -3 * ε ∧ base + Sc + P3 ≤ -3 * ε) ∧
    (base + Sa + P4 ≤ -3 * ε ∧ base + Sb + P4 ≤ -3 * ε ∧ base + Sc + P4 ≤ -3 * ε) := by
  intro q base Sa Sb Sc P1 P2 P3 P4
  dsimp [q, base, Sa, Sb, Sc, P1, P2, P3, P4]
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩⟩

/-- Theorem M3-B1 (`BR03`) Part 3: ALL 12 off-diagonal branches (`{S1, N/q0, (N/q0)^2/S1} × {P1, P2, P3, P4}`)
    in Regime R2 (`D3 ≥ s1`, outer saving `sav = s1`) universally across the 8D polytope (all `≤ -3ε`). -/
theorem m3_br03_offdiag_r2
    (qa qb r s n δ ε t0 t1 t2 s1 rp D2 D3 : ℝ)
    (hε : 0 < ε) (hδ : -ε / 100 ≤ δ) (hr : 0 < r)
    (hsum : qa + qb + r + s = 1 / 2 + δ)
    (hn_hi : n ≤ 1 / 2 - r - 3 * δ - 5 * ε)
    (hP1 : qa + (3 / 4) * qb ≥ 1 / 4 + (5 / 2) * s + (1 / 2) * δ + 12 * ε)
    (hP2 : qb ≥ 12 * s - 8 * δ + 12 * ε)
    (ht0_lo : 0 ≤ t0) (ht2_hi : t2 ≤ t1) (ht1_hi : t1 ≤ r + s - t0)
    (hs1_lo : 0 ≤ s1) (hs1_hi : s1 ≤ s) (hrp_r : rp ≤ r)
    (hD2_lo : 0 ≤ D2) (hD2_hi : D2 ≤ D3) (hD3_hi : D3 ≤ t2) :
    let q := qa + qb
    let base := (7 * q - 4) + 3 * t0 + 2 * t1 + 4 * t2 + 2 * s1 + 2 * rp - s1 +
                (1 / 2) * (4 * n - 3 * q + (1 / 2) * qb - (5 / 2) * t0)
    let Sa := (1 / 2) * s1
    let Sb := (1 / 2) * (n - q - t0)
    let Sc := (n - q - t0) - (1 / 2) * s1
    let P1 := (1 / 2) * (t2 - (1 / 2) * D2 - (1 / 2) * D3)
    let P2 := (1 / 2) * (n - q - t0 + qa + (1 / 2) * D2 - (1 / 2) * D3)
    let P3 := (1 / 2) * (n - q - t0 - (1 / 2) * D2 + (1 / 2) * D3)
    let P4 := (1 / 2) * (2 * (n - q - t0) + qa - t2 + (1 / 2) * D2 + (1 / 2) * D3)
    (base + Sa + P1 ≤ -3 * ε ∧ base + Sb + P1 ≤ -3 * ε ∧ base + Sc + P1 ≤ -3 * ε) ∧
    (base + Sa + P2 ≤ -3 * ε ∧ base + Sb + P2 ≤ -3 * ε ∧ base + Sc + P2 ≤ -3 * ε) ∧
    (base + Sa + P3 ≤ -3 * ε ∧ base + Sb + P3 ≤ -3 * ε ∧ base + Sc + P3 ≤ -3 * ε) ∧
    (base + Sa + P4 ≤ -3 * ε ∧ base + Sb + P4 ≤ -3 * ε ∧ base + Sc + P4 ≤ -3 * ε) := by
  intro q base Sa Sb Sc P1 P2 P3 P4
  dsimp [q, base, Sa, Sb, Sc, P1, P2, P3, P4]
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩⟩

/-- Self-contained 3-factor `SecondProp+` (`Corollary 1.1` in `PROOF_M3_UNIFORM_2D_QA.md`, used for
    pin-free `m = 5` Part I ladder): ALL 17 analytic ratios (`Diag1+` Terms 1–4, `Diag2+` Terms 5–7 +
    `r + s < n`, `OffDiag+` Order-B Terms 8–13, `Deg` Terms 14a–15b) universally for all `δ ≥ -ε/100`. -/
theorem m3_secondprop_plus_all_ratios
    (q r s n δ ε t0 t1 t2 e1 s1 rp D2 D3 : ℝ)
    (hε : 0 < ε) (hδ : -ε / 100 ≤ δ) (hr : 0 ≤ r)
    (hsum : q + r + s = 1 / 2 + δ)
    (hn_lo : q + 2 * δ + 5 * ε ≤ n)
    (hn_hi : n ≤ 1 / 2 - r - 3 * δ - 5 * ε)
    (h35 : (3 / 2) * r + (5 / 2) * s ≤ 1 / 4 - (15 / 2) * δ - 12 * ε)
    (ht0_lo : 0 ≤ t0) (ht2_lo : 0 ≤ t2) (ht2_hi : t2 ≤ t1) (ht1_hi : t1 ≤ r + s - t0)
    (he1s1 : e1 + s1 = t1) (he1_lo : 0 ≤ e1) (hs1_hi : s1 ≤ s)
    (hrp_r : rp ≤ r)
    (hD2_lo : 0 ≤ D2) (hD2_hi : D2 ≤ D3) (hD3_hi : D3 ≤ t2) :
    let B := (15 / 2) * q - 4 + (7 / 2) * t0 + 2 * t1 + 4 * t2 + 2 * s1 + 2 * rp
    (6 * δ + 10 * ε ≤ s ∧ r + s < n) ∧
    (n + 3 * q + t0 + t1 + 2 * t2 + rp - 2 ≤ -ε ∧
     2 * n + 2 * q + t1 + t2 + rp - 2 ≤ -ε ∧
     2 * q + t1 + rp - 1 ≤ -ε ∧
     n + q + t1 + rp - 1 - t0 - t2 ≤ -ε) ∧
    (n + 3 * q + s1 + 2 * t2 + 2 * rp - 2 - t0 ≤ -3 * ε ∧
     2 * n + 4 * q + 2 * t1 + 2 * t2 + 2 * rp - 3 ≤ -3 * ε ∧
     6 * q + 2 * t0 + 2 * t1 + 2 * t2 + s1 + 2 * rp - 3 ≤ -3 * ε) ∧
    (B + s1 + t2 - (1 / 2) * D2 - (3 / 2) * D3 ≤ -3 * ε ∧
     B + t2 - (1 / 2) * D2 - (1 / 2) * D3 ≤ -3 * ε ∧
     B + s1 + n - q - t0 - (1 / 2) * t2 - (1 / 2) * D2 ≤ -3 * ε ∧
     B + n - q - t0 - (1 / 2) * t2 - (1 / 2) * D2 + D3 ≤ -3 * ε ∧
     B + s1 + 2 * (n - q - t0 - t2) + D2 ≤ -3 * ε ∧
     B + 2 * (n - q - t0 - t2) + D2 + D3 ≤ -3 * ε) ∧
    ((11 / 2) * q - 3 + (3 / 2) * t0 + 2 * t1 + (7 / 2) * t2 - e1 + s1 + 2 * rp ≤ -3 * ε ∧
     (11 / 2) * q - 3 + (3 / 2) * t0 + 2 * t1 + (5 / 2) * t2 + s1 + 2 * rp ≤ -3 * ε ∧
     (9 / 2) * q + n - 3 + (1 / 2) * t0 + 2 * t1 + 2 * t2 - e1 + s1 + 2 * rp ≤ -3 * ε ∧
     (9 / 2) * q + n - 3 + (1 / 2) * t0 + 2 * t1 + t2 + s1 + 2 * rp ≤ -3 * ε) := by
  intro B
  dsimp [B]
  refine ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Universal continuum smooth Type II covering at `δ₀ = 10⁻³` (`θ = 0.501`, `η₀ = 6×10⁻⁵`,
    dyadic padded `δ' ∈ [-10⁻⁷, 1.001×10⁻³]`, `η' = 6.1×10⁻⁵`, `ε = 10⁻⁵`):
    `MainProp` covers `[0.4073, 0.4968]` (`< 1/2 - 3δ' - ε`) and ONE continuous closed-form `BR03`
    assignment covers ALL `ν ∈ [0.295, 0.408]` with strict overlap `> 0.0007`. -/
theorem m3_br03_smooth_continuum_delta1e3 :
    let δ_lo : ℝ := -1 / 10000000
    let δ_hi : ℝ := 1001 / 1000000
    let η' : ℝ := 61 / 1000000
    let ε : ℝ := 1 / 100000
    (∀ δ' R : ℝ, δ_lo ≤ δ' → δ' ≤ δ_hi → 96 / 1000 - η' ≤ R → R ≤ 96 / 1000 →
      R < 1 / 10 - 3 * δ' - ε ∧
      1 / 2 - R + 3 * δ' + ε < 4073 / 10000 ∧
      4968 / 10000 < 1 / 2 - 3 * δ' - ε) ∧
    (∀ δ' ν qa qb s : ℝ,
      δ_lo ≤ δ' → δ' ≤ δ_hi →
      295 / 1000 ≤ ν → ν ≤ 408 / 1000 →
      70 / 10000 ≤ s → s ≤ 70 / 10000 + η' →
      880 / 10000 ≤ qb → qb ≤ 880 / 10000 + η' →
      ν - 906 / 10000 ≤ qa → qa ≤ ν - 906 / 10000 + η' →
      let r := 1 / 2 + δ' - qa - qb - s;
      (-ε / 100 ≤ δ') ∧ 0 < qa ∧ 0 < qb ∧ 0 < r ∧ 0 < s ∧
      qa + qb + 2 * δ' + 5 * ε ≤ ν ∧
      ν ≤ 1 / 2 - r - 3 * δ' - 5 * ε ∧
      qa + (3 / 4) * qb ≥ 1 / 4 + (5 / 2) * s + (1 / 2) * δ' + 12 * ε ∧
      qb ≥ 12 * s - 8 * δ' + 12 * ε) := by
  intro δ_lo δ_hi η' ε
  constructor
  · intro δ' R hδlo hδhi hRlo hRhi
    dsimp [δ_lo, δ_hi, η', ε] at *
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro δ' ν qa qb s hδlo hδhi hνlo hνhi hslo hshi hqblo hqbhi hqalo hqahi r
    dsimp [δ_lo, δ_hi, η', ε, r] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith⟩

/-- Zero-Type-III Heath–Brown `K = 5` Collapse Theorem (`L = 0.295`, `U ∈ [0.4968, 1/2)`, `δ' ≤ 1.001×10⁻³`):
    Every surviving tuple `b₁ ≥ b₂ ≥ ... ≥ b_r ≥ W := U - L > 1/5` (`∑ b_i + S = 1`, `S ≥ 0`,
    `b₁ ≤ 1/2 + δ'`, escaping `[L, U]` on every subset sum + greedy `S`-padding) has `r ≤ 4` and
    satisfies EITHER `b₁ ∈ [U, 1/2 + δ']` (`High`, for any `r ∈ {1, 2, 3, 4}` with `U ≤ b₁`) OR
    `r = 4` with `b₁ ∈ [U/2, 1 - 3U/2] ⊂ [0.2484, 0.2548]` (`Quarter`). -/
theorem m3_hb_collapse_zero_typeIII
    (L U δ' : ℝ)
    (hL : L = 295 / 1000) (hUlo : 4968 / 10000 ≤ U) (hUhi : U < 1 / 2)
    (hδhi : δ' ≤ 1001 / 1000000) :
    let W := U - L
    let BI1 := 1 / 2 + δ'
    (1 / 5 < W ∧ 5 * W > 1) ∧
    (∀ b1 S : ℝ, b1 + S = 1 → 0 ≤ S → b1 ≤ BI1 → (b1 + S ≤ L ∨ U ≤ b1) →
      (4968 / 10000 ≤ b1 ∧ b1 ≤ 50101 / 100000)) ∧
    (∀ b1 b2 S : ℝ, b1 ≥ b2 → b1 + b2 + S = 1 → 0 ≤ S → b1 ≤ BI1 → (b1 + S ≤ L ∨ U ≤ b1) →
      (4968 / 10000 ≤ b1 ∧ b1 ≤ 50101 / 100000)) ∧
    (∀ b1 b2 b3 S : ℝ, b1 ≥ b2 → b2 ≥ b3 → b1 + b2 + b3 + S = 1 → 0 ≤ S → b1 ≤ BI1 → (b1 + S ≤ L ∨ U ≤ b1) →
      (4968 / 10000 ≤ b1 ∧ b1 ≤ 50101 / 100000)) ∧
    (∀ b1 b2 b3 b4 S : ℝ,
      b1 ≥ b2 → b2 ≥ b3 → b3 ≥ b4 → b4 ≥ W → 0 ≤ S →
      b1 + b2 + b3 + b4 + S = 1 → b1 ≤ BI1 →
      (b1 + S ≤ L ∨ U ≤ b1) →
      (b1 + b2 + S ≤ L ∨ b1 + b2 ≥ U) →
      (b3 + b4 + S ≤ L ∨ b3 + b4 ≥ U) →
      (b2 + b4 + S ≤ L ∨ b2 + b4 ≥ U) →
      (b2 + b3 + S ≤ L ∨ b2 + b3 ≥ U) →
      (4968 / 10000 ≤ b1 ∧ b1 ≤ 50101 / 100000) ∨
      (U / 2 ≤ b1 ∧ b1 ≤ 1 - (3 / 2) * U ∧ 2484 / 10000 ≤ b1 ∧ b1 ≤ 2548 / 10000)) := by
  intro W BI1
  refine ⟨⟨by dsimp [W]; linarith, by dsimp [W]; linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro b1 S hsum hS hb1 h1
    dsimp [BI1] at hb1; rcases h1 with h1L | h1U
    · exfalso; linarith
    · constructor <;> linarith
  · intro b1 b2 S h12 hsum hS hb1 h1
    dsimp [BI1] at hb1; rcases h1 with h1L | h1U
    · exfalso; linarith
    · constructor <;> linarith
  · intro b1 b2 b3 S h12 h23 hsum hS hb1 h1
    dsimp [BI1] at hb1; rcases h1 with h1L | h1U
    · exfalso; linarith
    · constructor <;> linarith
  · intro b1 b2 b3 b4 S h12 h23 h34 h4W hS hsum hb1 h1_or h12_or h34_or h24_or h23_or
    dsimp [W] at h4W; dsimp [BI1] at hb1
    rcases h1_or with h1S | h1U
    · right
      have h12U : b1 + b2 ≥ U := by rcases h12_or with h | h <;> linarith
      have h34U : b3 + b4 ≥ U := by rcases h34_or with h | h <;> linarith
      have h24U : b2 + b4 ≥ U := by rcases h24_or with h | h <;> linarith
      have h23U : b2 + b3 ≥ U := by rcases h23_or with h | h <;> linarith
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · left; constructor <;> linarith

/-- Self-contained Heath–Brown `K = 10` Five-Box Classification (`L ≤ 0.353`, `0.4993 ≤ U < 1/2`,
    `δ ≤ 2.1×10⁻⁴`, `M3 ≥ 0.164`), covering BOTH pin-free `m = 5` Families A & B. -/
theorem m3_hb_k10_five_boxes
    (L U M3 δ : ℝ)
    (hL_hi : L ≤ 353 / 1000)
    (hU_lo : 4993 / 10000 ≤ U) (hU_hi : U < 1 / 2)
    (hδ_hi : δ ≤ 21 / 100000)
    (hM3_lo : 164 / 1000 ≤ M3) :
    let W := U - L
    let BI1 := 1 / 2 + δ
    let BI2 := 3 / 4 + (3 / 2) * δ + 1 / 100000000
    (1 < 7 * W) ∧
    (∀ b1 S : ℝ, b1 + S = 1 → b1 ≤ BI1 → (S ≤ L ∨ U ≤ 0) → False) ∧
    (∀ b1 b2 S : ℝ, b1 + b2 + S = 1 → b2 ≤ b1 → b1 ≤ BI1 → b1 + b2 ≤ BI2 →
      (b2 + S ≤ L ∨ U ≤ b2) → False) ∧
    (∀ b1 b2 b3 S : ℝ, b1 + b2 + b3 + S = 1 → b3 ≤ b2 → b2 ≤ b1 →
      b1 ≤ BI1 → b1 + b2 ≤ BI2 → M3 ≤ S →
      (S ≤ L ∨ U ≤ 0) →
      (b2 + S ≤ L ∨ U ≤ b2) →
      (b3 + S ≤ L ∨ U ≤ b3) →
      (b2 + b3 + S ≤ L ∨ U ≤ b2 + b3) → False) ∧
    (∀ b1 b2 b3 b4 b5 b6 S : ℝ,
      b1 + b2 + b3 + b4 + b5 + b6 + S = 1 → 0 ≤ S →
      W ≤ b6 → b6 ≤ b5 → b5 ≤ b4 → b4 ≤ b3 → b3 ≤ b2 → b2 ≤ b1 →
      (b4 + b5 + b6 + S ≤ L ∨ U ≤ b4 + b5 + b6) →
      (b1 + b2 + b3 + S ≤ L ∨ U ≤ b1 + b2 + b3) →
      U / 3 ≤ b3 ∧ b3 ≤ (1 - U) / 3) ∧
    (∀ b1 b2 b3 b4 b5 S : ℝ,
      b1 + b2 + b3 + b4 + b5 + S = 1 → 0 ≤ S →
      W ≤ b5 → b5 ≤ b4 → b4 ≤ b3 → b3 ≤ b2 → b2 ≤ b1 →
      (b3 + b4 + b5 + S ≤ L ∨ U ≤ b3 + b4 + b5) →
      (b1 + b2 + S ≤ L ∨ U ≤ b1 + b2) →
      (b2 + b3 + S ≤ L ∨ U ≤ b2 + b3) →
      (b1 + b5 + S ≤ L ∨ U ≤ b1 + b5) →
      (b2 + b3 + b4 + S ≤ L ∨ U ≤ b2 + b3 + b4) →
      (4 * U - 1) / 3 ≤ b1 ∧ b1 ≤ 1 - (4 / 3) * U) ∧
    (∀ b1 b2 b3 b4 S : ℝ,
      b1 + b2 + b3 + b4 + S = 1 → 0 ≤ S →
      W ≤ b4 → b4 ≤ b3 → b3 ≤ b2 → b2 ≤ b1 →
      b1 ≤ BI1 → b1 + b2 ≤ BI2 → M3 ≤ b4 + S →
      (b1 + S ≤ L ∨ U ≤ b1) →
      (b1 + b2 + S ≤ L ∨ U ≤ b1 + b2) →
      (b3 + b4 + S ≤ L ∨ U ≤ b3 + b4) →
      (b2 + b4 + S ≤ L ∨ U ≤ b2 + b4) →
      (b2 + b3 + S ≤ L ∨ U ≤ b2 + b3) →
      (b1 + b4 + S ≤ L ∨ U ≤ b1 + b4) →
      (U ≤ b1 ∧ b1 ≤ BI1) ∨
      (U / 2 ≤ b2 ∧ b2 ≤ (1 - U) / 2) ∨
      ((1 - L) / 2 ≤ b1 ∧ b1 ≤ 2 - 3 * U - M3)) := by
  intro W BI1 BI2
  refine ⟨by dsimp [W]; linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b1 S hsum hb1 hS
    dsimp [BI1] at hb1; rcases hS with h1 | h2 <;> linarith
  · intro b1 b2 S hsum h21 hb1 hb12 h2
    dsimp [BI1] at hb1; dsimp [BI2] at hb12; rcases h2 with h2a | h2b <;> linarith
  · intro b1 b2 b3 S hsum h32 h21 hb1 hb12 hM3 hS h2 h3 h23
    dsimp [BI1] at hb1; dsimp [BI2] at hb12
    rcases hS with hSa | hSb
    · rcases h2 with h2a | h2b
      · rcases h3 with h3a | h3b
        · rcases h23 with h23a | h23b <;> linarith
        · linarith
      · linarith
    · linarith
  · intro b1 b2 b3 b4 b5 b6 S hsum hS hW h65 h54 h43 h32 h21 h456 h123
    dsimp [W] at hW
    have h456U : U ≤ b4 + b5 + b6 := by rcases h456 with ha | hb <;> linarith
    have h123U : U ≤ b1 + b2 + b3 := by rcases h123 with ha | hb <;> linarith
    constructor <;> linarith
  · intro b1 b2 b3 b4 b5 S hsum hS hW h54 h43 h32 h21 h345 h12 h23 h15 h234
    dsimp [W] at hW
    have h345U : U ≤ b3 + b4 + b5 := by rcases h345 with ha | hb <;> linarith
    have h234U : U ≤ b2 + b3 + b4 := by rcases h234 with ha | hb <;> linarith
    have h12U : U ≤ b1 + b2 := by rcases h12 with ha | hb <;> linarith
    have h23L : b2 + b3 + S ≤ L := by rcases h23 with ha | hb <;> linarith
    have h15U : U ≤ b1 + b5 := by rcases h15 with ha | hb <;> linarith
    constructor <;> linarith
  · intro b1 b2 b3 b4 S hsum hS hW h43 h32 h21 hb1 hb12 hM3 h1 h12 h34 h24 h23 h14
    dsimp [W] at hW; dsimp [BI1] at hb1; dsimp [BI2] at hb12
    rcases h1 with h1L | h1U
    · have h12U : U ≤ b1 + b2 := by rcases h12 with ha | hb <;> linarith
      rcases h34 with h34L | h34U
      · have h24U : U ≤ b2 + b4 := by rcases h24 with ha | hb <;> linarith
        have h23U : U ≤ b2 + b3 := by rcases h23 with ha | hb <;> linarith
        have h14U : U ≤ b1 + b4 := by rcases h14 with ha | hb <;> linarith
        right; right; constructor <;> linarith
      · right; left; constructor <;> linarith
    · left; exact ⟨h1U, hb1⟩

/-- Universal continuum `BR02` Part II certificate at `δ₀ = 10⁻³` (`θ = 0.501`, `η₀ = 6×10⁻⁵`,
    dyadic `δ' ∈ [-10⁻⁷, 1.001×10⁻³]`, `η' = 6.1×10⁻⁵`, `ε₀ = 10⁻⁶`, `c_margin = 5×10⁻⁵`):
    - (a) `High` (`ν ∈ [0.4968, 0.50101]`): greedy `q₁ ∈ [0.020, 0.020 + η']`, `c_g1 = 0.013`,
          `BR02 (s₁ = 1, s₂ = 0)` + exact `Σ₂` Weil saving `< -1/5`;
    - (b) `Quarter` (`ν ∈ [0.2484, 0.2548]`): greedy `q₂ ∈ [ν - 2.35×10⁻³, ν - 2.35×10⁻³ + η']`,
          `c_g1 = 2.22×10⁻³`, `BR02 (s₁ = 2, s₂ ∈ {0, 1})` universally across ALL `Mrem`! -/
theorem m3_smooth_delta1e3_part2_continuum :
    let δ_hi : ℝ := 1001 / 1000000
    let η' : ℝ := 61 / 1000000
    let ε0 : ℝ := 1 / 1000000
    let cm : ℝ := 5 / 100000
    (∀ ν q1 δ' Mrem : ℝ,
      4968 / 10000 ≤ ν → ν ≤ 50101 / 100000 →
      -1 / 10000000 ≤ δ' → δ' ≤ δ_hi →
      20 / 1000 ≤ q1 → q1 ≤ 20 / 1000 + η' →
      let q2 := 1 / 2 + δ' - q1
      let c_g1 : ℝ := 13 / 1000
      let γ_max := 50101 / 100000 - (1 / 2 - 1 / 10000000 - (20 / 1000 + η'))
      let c_req := 2 * δ_hi + γ_max + ε0
      let D_hi := q2 + c_g1
      let d1_tot := q1 + c_req + 1 / 1000000
      let max_pull := (1 / 2) * (d1_tot + D_hi) + 1 / 1000000
      1 / 2 + δ' - (c_req + 1 / 1000000) - max_pull ≤ Mrem → Mrem ≤ 1 / 2 + δ' →
      2 * c_g1 > c_req + cm ∧ c_g1 > 2 * δ_hi + ε0 + cm ∧
      ν - D_hi > 1 / 1000 ∧
      (ν - 3 / 4 + (1 / 2) * δ_hi + ε0 < -(1 / 5 : ℝ) ∧ -(1 / 4 : ℝ) + (3 / 2) * δ_hi + 2 * ε0 < -(1 / 5 : ℝ)) ∧
      d1_tot < q2 - 1 / 100 ∧ (1 / 4) * (2 * ν - D_hi - d1_tot) > c_req + cm ∧
      (1 / 4) * Mrem > c_req + cm ∧ (1 / 4) * (2 * ν - Mrem) > c_req + cm) ∧
    (∀ ν q2 δ' Mrem : ℝ,
      2484 / 10000 ≤ ν → ν ≤ 2548 / 10000 →
      -1 / 10000000 ≤ δ' → δ' ≤ δ_hi →
      let γ : ℝ := 235 / 100000
      let c_g1 : ℝ := 222 / 100000
      ν - γ ≤ q2 → q2 ≤ ν - γ + η' →
      let c_req := 2 * δ_hi + γ + ε0
      let D_lo := ν - γ
      let D_hi := ν - γ + η' + c_g1
      let r1p_max := 1 / 2 + δ_hi - D_lo
      let qbh := c_req + 1 / 1000000
      let cap1_1 := 2 * ν - D_hi - 4 * (c_req + cm) - η'
      let cap1_2 := 2 * ν - D_hi - 8 * (c_req + cm) - η'
      let max_pull := (1 / 2) * (r1p_max + qbh + 2 * η' + 2 * D_hi) + 2 / 1000000
      1 / 2 + δ' - qbh - max_pull ≤ Mrem → Mrem ≤ 1 / 2 + δ' →
      2 * c_g1 > c_req + cm ∧ c_g1 > 2 * δ_hi + ε0 + cm ∧ ν - D_hi > 5 / 100000 ∧
      r1p_max + qbh < min (D_lo - 1 / 1000 - η') cap1_1 + min (D_lo - 1 / 1000 - η') cap1_2 ∧
      ((8 * (c_req + cm) < Mrem ∧ Mrem < 2 * ν - 8 * (c_req + cm)) ∨
       (Mrem > 40 / 100 ∧ 16 * (c_req + cm) < Mrem - (ν - 8 * (c_req + cm) - η') ∧
        Mrem - (ν - 8 * (c_req + cm) - η') < 2 * ν - 16 * (c_req + cm) ∧
        ν - 8 * (c_req + cm) - η' > 1 / 10))) := by
  intro δ_hi η' ε0 cm
  constructor
  · intro ν q1 δ' Mrem hνlo hνhi hδlo hδhi hq1lo hq1hi q2 c_g1 γ_max c_req D_hi d1_tot max_pull hMlo hMhi
    dsimp [δ_hi, η', ε0, cm, q2, c_g1, γ_max, c_req, D_hi, d1_tot, max_pull] at *
    refine ⟨by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩,
            by linarith, by linarith, by linarith, by linarith⟩
  · intro ν q2 δ' Mrem hνlo hνhi hδlo hδhi γ c_g1 hq2lo hq2hi c_req D_lo D_hi r1p_max qbh cap1_1 cap1_2 max_pull hMlo hMhi
    dsimp [δ_hi, η', ε0, cm, γ, c_g1, c_req, D_lo, D_hi, r1p_max, qbh, cap1_1, cap1_2, max_pull] at *
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
    · have h1 : min (ν - 235 / 100000 - 1 / 1000 - 61 / 1000000)
                    (2 * ν - (ν - 235 / 100000 + 61 / 1000000 + 222 / 100000) - 4 * (2 * (1001 / 1000000) + 235 / 100000 + 1 / 1000000 + 5 / 100000) - 61 / 1000000)
                > 22 / 100 := by
        apply lt_min <;> linarith
      have h2 : min (ν - 235 / 100000 - 1 / 1000 - 61 / 1000000)
                    (2 * ν - (ν - 235 / 100000 + 61 / 1000000 + 222 / 100000) - 8 * (2 * (1001 / 1000000) + 235 / 100000 + 1 / 1000000 + 5 / 100000) - 61 / 1000000)
                > 20 / 100 := by
        apply lt_min <;> linarith
      linarith
    · by_cases hM : Mrem < 45 / 100
      · left; constructor <;> linarith
      · right; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Pin-Free Zero-Smoothness 5-Factor (`m = 5`) Families (Part I 4-Step Ladder, exact `m3_hb_k10_five_boxes`
    hypothesis containment, `4C` at `ν = b₁ ≈ 1/2` via `BR02 (s₁ = 1, s₂ = 0)` + exact `Σ₂` saving,
    Exact Rational Asymptotic Lower Densities, Pure-5-Prime PNT Coefficients, AND Balanced `m = 3` `τ₄` Density). -/
theorem m3_m5_pinfree_families_and_density :
    (let δp : ℝ := 5001 / 100000000
     let eps_s : ℝ := 2 / 100000
     let a1 : ℝ := 234 / 10000; let b1 : ℝ := 23601 / 1000000
     let a2 : ℝ := 819 / 10000; let b2 : ℝ := 82101 / 1000000
     let a3 : ℝ := 1029 / 10000; let b3 : ℝ := 103101 / 1000000
     let a4 : ℝ := 1253 / 10000; let b4 : ℝ := 125501 / 1000000
     let U := 1 / 2 - 3 * δp - 1 / 10000000
     let s0_lo := 1 / 2 - a2 + 3 * δp + 1 / 10000000
     let s1_lo := 1 / 2 + 3 * δp + 5 * eps_s - a1 - a2
     let s1_hi := 1 / 2 - 3 * δp - 5 * eps_s - b1
     let s2_lo := 1 / 2 + 3 * δp + 5 * eps_s - a3 - a1
     let s2_hi := 1 / 2 - 3 * δp - 5 * eps_s - b3
     let s3_lo := 1 / 2 + 3 * δp + 5 * eps_s - a4 - a1
     let s3_hi := 1 / 2 - 3 * δp - 5 * eps_s - b4
     let lim_s := 1 / 2 - 15 * δp - 24 * eps_s
     let q0_lo := 1 / 2 - 1 / 100000000 - (b1 + b2 + b3 + b4)
     let q0_hi := 1 / 2 + δp - (a1 + a2 + a3 + a4)
     let M3 := min (q0_lo - 4 * δp) ((a1 + a2 + a3 + a4) / 2 - 2 * δp) - 1 / 1000000
     let prod_f : ℝ := ((236 - 234) / 236) * ((821 - 819) / 821) * ((1031 - 1029) / 1031) * ((1255 - 1253) / 1255)
     let sieve_f : ℝ := 1 - ((236 - 234) / 234 + (821 - 819) / 819 + (1031 - 1029) / 1029 + (1255 - 1253) / 1253)
     b1 < a2 ∧ b2 < a3 ∧ b3 < a4 ∧ b4 < q0_lo ∧
     b2 < 1 / 10 - 3 * δp - 1 / 100000 ∧
     6 * δp + 10 * eps_s < a1 ∧
     3 * b1 + 5 * b2 < lim_s ∧ 3 * b3 + 5 * b1 < lim_s ∧ 3 * b4 + 5 * b1 < lim_s ∧
     s0_lo < s1_hi ∧ s1_lo < s2_hi ∧ s2_lo < s3_hi ∧
     (s3_lo ≤ 353 / 1000 ∧ 4993 / 10000 ≤ U ∧ U < 1 / 2 ∧ δp ≤ 21 / 100000 ∧ 164 / 1000 ≤ M3) ∧
     (sieve_f * prod_f > 628 / 10000000000000 ∧ prod_f / (2 * (q0_hi + 2 / 1000)) > 189 / 1000000000000) ∧
     (∀ ν Mrem : ℝ, U ≤ ν → ν ≤ 1 / 2 + δp →
       let q2_hi := 1 / 2 + δp - a1
       let q2_lo := 1 / 2 - 1 / 100000000 - b1
       let γ_max := (1 / 2 + δp) - q2_lo
       let c_req := 2 * δp + γ_max + 1 / 1000000
       let d1_tot := b1 + c_req + 1 / 1000000
       let max_pull := (1 / 2) * (d1_tot + q2_hi) + 1 / 1000000
       1 / 2 - 1 / 100000000 - (c_req + 1 / 1000000) - max_pull ≤ Mrem → Mrem ≤ 1 / 2 + δp →
       2 * a1 > c_req + 1 / 1000 ∧ a1 > 2 * δp + 1 / 1000 ∧
       ν - q2_hi > 2 / 100 ∧
       (ν - 3 / 4 + (1 / 2) * δp + 1 / 1000000 < -(1 / 5 : ℝ) ∧ -(1 / 4 : ℝ) + (3 / 2) * δp + 2 / 1000000 < -(1 / 5 : ℝ)) ∧
       d1_tot < q2_lo - 1 / 10 ∧
       (1 / 4) * (2 * ν - q2_hi - d1_tot) > c_req + 1 / 1000 ∧
       (1 / 4) * Mrem > c_req + 1 / 1000 ∧ (1 / 4) * (2 * ν - Mrem) > c_req + 1 / 1000)) ∧
    (let δp : ℝ := 20001 / 100000000
     let eps_s : ℝ := 2 / 100000
     let a1 : ℝ := 2348 / 100000; let b1 : ℝ := 235201 / 10000000
     let a2 : ℝ := 8248 / 100000; let b2 : ℝ := 825201 / 10000000
     let a3 : ℝ := 10298 / 100000; let b3 : ℝ := 1030201 / 10000000
     let a4 : ℝ := 12488 / 100000; let b4 : ℝ := 1249201 / 10000000
     let U := 1 / 2 - 3 * δp - 1 / 10000000
     let s0_lo := 1 / 2 - a2 + 3 * δp + 1 / 10000000
     let s1_lo := 1 / 2 + 3 * δp + 5 * eps_s - a1 - a2
     let s1_hi := 1 / 2 - 3 * δp - 5 * eps_s - b1
     let s2_lo := 1 / 2 + 3 * δp + 5 * eps_s - a3 - a1
     let s2_hi := 1 / 2 - 3 * δp - 5 * eps_s - b3
     let s3_lo := 1 / 2 + 3 * δp + 5 * eps_s - a4 - a1
     let s3_hi := 1 / 2 - 3 * δp - 5 * eps_s - b4
     let lim_s := 1 / 2 - 15 * δp - 24 * eps_s
     let q0_lo := 1 / 2 - 1 / 100000000 - (b1 + b2 + b3 + b4)
     let q0_hi := 1 / 2 + δp - (a1 + a2 + a3 + a4)
     let M3 := min (q0_lo - 4 * δp) ((a1 + a2 + a3 + a4) / 2 - 2 * δp) - 1 / 1000000
     let prod_f : ℝ := ((2352 - 2348) / 2352) * ((8252 - 8248) / 8252) * ((10302 - 10298) / 10302) * ((12492 - 12488) / 12492)
     let sieve_f : ℝ := 1 - ((2352 - 2348) / 2348 + (8252 - 8248) / 8248 + (10302 - 10298) / 10298 + (12492 - 12488) / 12488)
     b1 < a2 ∧ b2 < a3 ∧ b3 < a4 ∧ b4 < q0_lo ∧
     b2 < 1 / 10 - 3 * δp - 1 / 100000 ∧
     6 * δp + 10 * eps_s < a1 ∧
     3 * b1 + 5 * b2 < lim_s ∧ 3 * b3 + 5 * b1 < lim_s ∧ 3 * b4 + 5 * b1 < lim_s ∧
     s0_lo < s1_hi ∧ s1_lo < s2_hi ∧ s2_lo < s3_hi ∧
     (s3_lo ≤ 353 / 1000 ∧ 4993 / 10000 ≤ U ∧ U < 1 / 2 ∧ δp ≤ 21 / 100000 ∧ 164 / 1000 ≤ M3) ∧
     (sieve_f * prod_f > 102 / 1000000000000000 ∧ prod_f / (2 * (q0_hi + 2 / 1000)) > 304 / 1000000000000000) ∧
     (∀ ν Mrem : ℝ, U ≤ ν → ν ≤ 1 / 2 + δp →
       let q2_hi := 1 / 2 + δp - a1
       let q2_lo := 1 / 2 - 1 / 100000000 - b1
       let γ_max := (1 / 2 + δp) - q2_lo
       let c_req := 2 * δp + γ_max + 1 / 1000000
       let d1_tot := b1 + c_req + 1 / 1000000
       let max_pull := (1 / 2) * (d1_tot + q2_hi) + 1 / 1000000
       1 / 2 - 1 / 100000000 - (c_req + 1 / 1000000) - max_pull ≤ Mrem → Mrem ≤ 1 / 2 + δp →
       2 * a1 > c_req + 1 / 1000 ∧ a1 > 2 * δp + 1 / 1000 ∧
       ν - q2_hi > 2 / 100 ∧
       (ν - 3 / 4 + (1 / 2) * δp + 1 / 1000000 < -(1 / 5 : ℝ) ∧ -(1 / 4 : ℝ) + (3 / 2) * δp + 2 / 1000000 < -(1 / 5 : ℝ)) ∧
       d1_tot < q2_lo - 1 / 10 ∧
       (1 / 4) * (2 * ν - q2_hi - d1_tot) > c_req + 1 / 1000 ∧
       (1 / 4) * Mrem > c_req + 1 / 1000 ∧ (1 / 4) * (2 * ν - Mrem) > c_req + 1 / 1000)) ∧
    (((1 : ℝ) - ((1245 - 1240) / 1240 + (1285 - 1280) / 1280)) *
     ((1245 - 1240) / 1245) * ((1285 - 1280) / 1285) > 155 / 10000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num,
            ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
            ⟨by norm_num, by norm_num⟩, ?_⟩
    intro ν Mrem hνlo hνhi hMlo hMhi
    refine ⟨by norm_num, by norm_num, by linarith, ⟨by linarith, by norm_num⟩, by norm_num,
            by linarith, by linarith, by linarith⟩
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num,
            ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
            ⟨by norm_num, by norm_num⟩, ?_⟩
    intro ν Mrem hνlo hνhi hMlo hMhi
    refine ⟨by norm_num, by norm_num, by linarith, ⟨by linarith, by norm_num⟩, by norm_num,
            by linarith, by linarith, by linarith⟩

end M3UniformCert

