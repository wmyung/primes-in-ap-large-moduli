# Lean 4 Real-Algebraic & Rational Exponent Certificates (`PrimesLargeModuli`)

**Toolchain**: Lean 4 `v4.20.0`, Mathlib `v4.20.0` (pinned in `lean-toolchain` and `lake-manifest.json`).

## Honest Scope Boundary
This Lean 4 package machine-checks (**16 exported theorems**, 0 `sorry`, 0 errors, 0 warnings, default heartbeats, standard axioms `[propext, Classical.choice, Quot.sound]` only) the **real-algebraic/rational exponent inequalities, 8D/7D GCD polytope ratios, universal divisor-splitting ladders, Heath–Brown $K = 5$ and $K = 10$ classifications, Two-Phase 2D continuum bounds, $\Sigma_2$ Weil saving bounds, and exact rational asymptotic lower density / PNT coefficient bounds** used in `paper/primes_ap_large_moduli.tex`.

It does **not** formalize primes, arithmetic progressions, Siegel–Walfisz, Kuznetsov/spectral large sieves, Fourier/Poisson summation, or Bombieri–Weil bounds; all analytic reductions are proved inline in `paper/primes_ap_large_moduli.tex`.

## Modules
- `PrimesLargeModuli/M3FixedCert.lean` (7 theorems): Part I (Fixed-$a$ smooth $\theta = 10/19 - \varepsilon$, zero-smoothness $3$-factor $81/154 - \varepsilon$ with $> 0.60\%$ lower density at $0.5255$, $4$-factor $571/1085 - \varepsilon$).
- `PrimesLargeModuli/M3UniformCert.lean` (9 theorems): Part II (Uniform-in-$a$ 4-factor Type II floor $L = 1/4 + 33.5\delta + O(\varepsilon)$, 3-factor `SecondProp+`, smooth $\mathrm{EH}(1/2 + 10^{-3})$ via zero-Type-III Heath–Brown $K = 5$ collapse, Heath–Brown $K = 10$ 5-box classification, pin-free $5$-factor `4C` + lower densities + pure-5-prime PNT coefficients, and balanced $m = 3$ $\tau_4$ density).
- `AxiomCheck.lean`: Verifies all 16 exported declarations depend solely on `[propext, Classical.choice, Quot.sound]`.

## Build & Verify
```bash
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake env lean AxiomCheck.lean
```
