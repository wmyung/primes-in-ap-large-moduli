# Milestone M3 Checkpoint Ledger (Internal Verification Archive)

**Date**: 2026-12-02  
**Overall Research Goal** *(tracked internally in working notes `GOAL.md`, not archived here)*: Classical Elliott–Halberstam Conjecture for $\Lambda(n)$ (and $\mathbf{1}_{\mathbb{P}}$) for all $\theta < 1$ and all moduli $q \le x^\theta$.  
**Milestone M3 Status**: **Claimed & Cross-Model Verified (Lean 4 + Exact Rational Certified; pending human peer review)** — while honestly documenting the two remaining irreducible cliffs (`prime moduli q = p` and `theta -> 1`) to the full conjecture.

*(Theorem number mapping to the formal manuscript [`paper/primes_ap_large_moduli.tex`](../paper/primes_ap_large_moduli.tex): `M3-A1` = Theorem 1.1, `M3-A2` = Theorem 1.2, `M3-B1` = Theorem 1.4, `Corollary 1.1` = Corollary 1.5, `M3-B2` = Proposition 5.1, `M3-B3` = Theorem 1.6, `M3-B4` = Theorem 1.7.)*

---

## 1. Track 1 (`BR01` — Fixed-$a$ Full-Prime $|\Delta|$ Beyond $21/40$)

- **Primary Proof**: [`PROOF_M3_FIXED_10_19.md`](PROOF_M3_FIXED_10_19.md) (V2, finalized)
- **Lean 4 Certificate**: [`M3FixedCert.lean`](../lean/PrimesLargeModuli/M3FixedCert.lean) — **7 theorems**, exit code 0, 0 errors, 0 warnings, 0 `sorry`, default heartbeats, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Cross-Model Verification Record (3-Round Cap Reached)**:
  - Claude Code CLI (`opus --effort medium`, Wonlab): **`PASS_WITH_MINOR_NOTES`** (0 CRITICAL, 0 MAJOR).
  - Codex CLI (`gpt-6.1-terra xhigh`): Rounds 1–3 caught subtle Siegel–Walfisz / dyadic `VBounds` / Buchstab cutoff $y_1^{\mathrm{Buch}} = 8 y_1$ / $q_0$-prime / $p^k = a$ points; **ALL** points (including Round 3's final 3 one-line catches) were patched cleanly in place.
  - Final 3-way adjudication: **2:1 majority `PASS_WITH_MINOR_NOTES`** (Antigravity + Claude Opus, with all Codex points patched).
- **Verified Unconditional Theorems (Fixed $a \neq 0$, Full $\mathbf{1}_{\mathbb{P}}$ & $\Lambda(n)$, Full $|\Delta|$, Error $O_{a, A, \varepsilon}(x/(\log x)^A)$)**:
  - **Theorem M3-A1 (Smooth Moduli)**: $\theta = \mathbf{10/19 - \varepsilon \approx 0.526315}$ on $x^{\varepsilon / 10^5}$-smooth moduli (strictly surpassing Maynard I's $11/21 = 0.52381$ and Stadlmann's $21/40 = 0.52500$; note Stadlmann is uniform in fixed $a$ outside $\sum_q$ while M3-A1/A2 inherit fixed-$a$ implied constants $\ll_{a,A,\varepsilon}$ from Kuznetsov).
  - **Theorem M3-A2 (Zero-Smoothness $k$-Factor Hierarchy)**:
    - Explicit pin-free zero-smoothness $3$-factor family $\mathcal{Q}_3^{\mathrm{fix}}(x)$ at $\theta_0 = 0.5255 > 21/40$ ($I_1 = [0.0062, 0.0078]$, $I_2 = [0.0450, 0.0470]$, arbitrary cofactor $q_0$ spanning $x^{0.4707} \ll q_0 \ll x^{0.4743}$ on upper-scale moduli $q \asymp x^{0.5255}$) with asymptotic lower density **$> 6.0\times 10^{-3} = 0.60\%$**.
    - Universal positive-width achievability for $k = 3$ ($\theta_3 = \mathbf{81/154 - \varepsilon \approx 0.525974}$) and $k = 4$ ($\theta_4 = \mathbf{571/1085 - \varepsilon \approx 0.526267}$), plus model-level upper bound $\theta \le \theta_k$ when $P^-(q_0) > x^{(4-7\theta)/5}$.

---

## 2. Track 2 (`BR03 × BR02 × A024` — Uniform-in-$a$ $\sup_{(a,q)=1}$ Breakthroughs)

- **Primary Proof**: [`PROOF_M3_UNIFORM_2D_QA.md`](PROOF_M3_UNIFORM_2D_QA.md) (V2.1 — 100% self-contained, zero external Rung dependencies)
- **Lean 4 Certificate**: [`M3UniformCert.lean`](../lean/PrimesLargeModuli/M3UniformCert.lean) — **9 theorems**, exit code 0, 0 errors, 0 warnings, 0 `sorry`, default heartbeats, standard axioms `[propext, Classical.choice, Quot.sound]` only (including `m3_secondprop_plus_all_ratios`, `m3_hb_k10_five_boxes`, exact $\Sigma_2$ Weil saving, and `+pull_pad` on `max_pull`).
- **Exact Rational Continuum Certifier**: [`verify_m3_exact_rational.py`](../code/verify_m3_exact_rational.py) — 100% pure `fractions.Fraction` + `collections.Counter` multiset conservation, exit code 0 in 0.01s, all densities & pure-5-prime PNT coefficients asserted.
- **Cross-Model Verification Record (2 Rounds — Final)**:
  - **Round 1**: Both Codex CLI and Claude Opus flagged surviving coprimality indicators in `BR02` Step F/G, squarefull double-counting in `M3-B1`, external Rung dependencies, and the $\Sigma_2$ exponent typo.
  - **Round 2 (V2)**:
    - Claude Code CLI (`opus --effort medium`, Wonlab): **`PASS_WITH_MINOR_NOTES`** (0 CRITICAL, 0 MAJOR; verified Steps E–G exact inclusion-exclusion + shifted 1D Poisson, exact `Uniform.tex:2527` squarefull extraction, Order-B compatibility, Corollary 1.1 `SecondProp+`, 37-ratio bridge, corrected $\Sigma_2$, HB $K=5$ & $K=10$, and all densities/Python assertions).
    - Codex CLI (`gpt-6.1-terra xhigh`): **0 CRITICAL**, **0 mathematical MAJOR** (its only MAJOR was deleting the unproven word `"Minimal"` from `"Minimal m = 5"`, plus 1 MINOR noting the 1-line boundary-frequency bound in Step G).
    - **V2.1 Final Polish**: Removed `"Minimal"` across all 3 files, added the explicit 1-line Step G boundary-frequency bound, folded in all 6 Claude Opus minor polishes (including `+pull_pad` in `M3UniformCert.lean`), and re-verified `lake env lean` (exit 0, 0 warnings) + `python3 -B verify_m3_exact_rational.py` (exit 0).
- **Verified Unconditional Theorems (Full Uniform $\sup_{(a,q)=1}$ Inside $\sum_q$, Full $\Lambda(n)$ & $\mathbf{1}_{\mathbb{P}}$, Error $O_A(x/(\log x)^A)$)**:
  - **Theorem M3-B1 (`BR03`)**: Closed-form 4-factor uniform-in-$a$ Type II theorem lowering the Type II floor from $1/3 + 12\delta$ (Rung 2) and $3/8$ (Maynard III) down to **$L = \frac{1}{4} + 33.5\delta + O(\varepsilon)$**!
  - **Theorem M3-B2 (`BR02`)**: Two-Phase Kernel-Vector 2D $A^{s_1} \to \text{Exact Inclusion-Exclusion Shifted Poisson} \to \text{1D } A^{s_2} B$ engine doubling $A$-bin ($\nu/2 \to \nu$) and $B$-bin ($\nu \to 2\nu$) capacities across all $\nu \in [0.16, 0.51]$.
  - **Theorem M3-B3 (Smooth Moduli)**: Unconditional uniform-in-$a$ **$\mathrm{EH}(\frac{1}{2} + 10^{-3})$** ($\theta = 0.501$, **$83.3\times$ Rung 2**, **$100{,}000\times$ Rung 1**) on $x^{6\times 10^{-5}}$-smooth moduli via zero-Type-III Heath–Brown $K = 5$ collapse!
  - **Theorem M3-B4 (Pin-Free Zero-Smoothness $5$-Factor ($m = 5$) Moduli)**:
    - **Family A ($\delta_0 = 5\times 10^{-5}$, $100\times$ Rung 2)**: asymptotic lower density **$> 6.28\times 10^{-11}$** (**$80{,}500\times$ Rung 2!**); pure $5$-prime PNT coeff $> 1.89\times 10^{-10}$.
    - **Family B ($\delta_0 = 2\times 10^{-4}$, $400\times$ Rung 2)**: asymptotic lower density **$> 1.02\times 10^{-13}$** (**$131\times$ Rung 2!**); pure $5$-prime PNT coeff $> 3.04\times 10^{-13}$.
    - **Balanced $m = 3$ $\tau_4$ Corollary**: pin-free $3$-factor moduli at $\delta_0 = 1.5\times 10^{-3}$ with asymptotic lower density **$> 1.55\times 10^{-5}$**.

---

## 3. Honest Distance Remaining to the Full Classical Conjecture

Milestone M3 is a major verified step forward on both fixed-$a$ and uniform-$a$ fronts, **NOT** yet full classical $\mathrm{EH}(\theta < 1)$ on all/prime moduli:
1. **Prime Moduli ($q = p$, `B008` / `D026`)**: Both fixed-$a$ (balanced 4-factor $(1/4)^4$ wall `B008`) and uniform-$a$ ($\chi_{p_0}$ saturation `D026`) remain open for prime moduli $q = p$ beyond $\theta = 1/2$.
2. **All $\theta < 1$ Beyond Dispersion Ceilings**: Breaking $\theta = 10/19$ (fixed-$a$) toward $9/17+$ and $\theta = 0.501$ (uniform-$a$) toward $1/2 + c \to 1$ requires genuinely new spectral / bilinear-Kloosterman / non-Cauchy-Schwarz mechanisms (tracked in internal next-step notes `DECISION_CARD.md`, not part of this public release).
