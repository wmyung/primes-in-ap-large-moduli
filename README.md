# Primes in Arithmetic Progressions to Large Moduli Beyond 21/40 (Fixed Residue) and Beyond 1/2 with Uniform Residue Classes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24753125.svg)](https://doi.org/10.5281/zenodo.24753125)
[![License: MIT](https://img.shields.io/badge/Code%20%26%20Lean-MIT-blue.svg)](LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Manuscript%20%26%20Explainer-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Woojae Myung  
**Affiliation:** Department of Neuropsychiatry, Seoul National University Bundang Hospital, 82 Gumi-ro, 173beon-gil, Bundang-gu, Seongnam 13620, Republic of Korea  
**Contact:** `wmyung@snu.ac.kr`  
**Version:** `v1.0.1` · **Zenodo DOI:** [`10.5281/zenodo.24753125`](https://doi.org/10.5281/zenodo.24753125) ([`v1.0.1`](https://doi.org/10.5281/zenodo.24753126)) · **Preprint PDF:** [`paper/primes_ap_large_moduli.pdf`](paper/primes_ap_large_moduli.pdf) · **Plain-Language Guide (EN / 한국어):** [`EXPLAINER.md`](EXPLAINER.md)

---

> [!NOTE]
> ### Author's Note: Non-Specialist Background, AI Collaboration, and Invitation to Mathematicians
>
> **Who wrote this.** I am a psychiatry researcher, not a specialist in analytic number theory. This repository is an open-research inquiry conducted as an amateur mathematician: working carefully with AI tools, Lean 4 formal verification, and exact rational arithmetic, I set out to study the Elliott–Halberstam barrier beyond $\theta = 1/2$ and share every proof, script, intermediate verification record, and limitation transparently.
>
> **How it was made.** The manuscript, Python exact-rational certifier, and Lean 4 formalization were developed in an interactive multi-agent AI workflow under my direction—orchestrated with Google Gemini / Antigravity, with independent **read-only** adversarial review passes by OpenAI Codex and Anthropic Claude models. Those automated reviews caught genuine technical bugs during drafting (for example, surviving coprimality indicators after 2D Weyl–van der Corput differencing, squarefull double-counting in 4-factor extraction, a missing $1$-bounded weight hypothesis, and an exact rational fraction typo), all of which were repaired and re-checked before release. I take sole responsibility for every mathematical statement, citation, and line of code.
>
> **What has been checked, and what has not.**
> - *Formally checked in Lean 4:* **16 exported `theorem` declarations across 2 modules** (`lean/PrimesLargeModuli/`, Lean `v4.20.0`, Mathlib `v4.20.0`), with zero `sorry`, zero warnings, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), audited by `lake env lean AxiomCheck.lean`. These machine-check the **real-algebraic/rational exponent inequalities, $8\mathrm{D}/7\mathrm{D}$ GCD polytope ratios, universal divisor-splitting ladders, Heath–Brown $K = 5$ and $K = 10$ classifications, Two-Phase 2D continuum bounds, $\Sigma_2$ Weil saving bounds, and the rational inequalities underlying the asymptotic lower density / PNT coefficient bounds** (not the analytic Mertens or Prime Number Theorems themselves). **The analytic proof body** (Fourier/Poisson summation, inclusion-exclusion, Cauchy–Schwarz, Bombieri–Weil, Kuznetsov/spectral large sieve, and sieve reductions—combining our inline arguments with the cited Maynard/Bombieri/Shiu/Heath-Brown/Pascadi theorems) is **not** formalized in Lean; see [`lean/README.md`](lean/README.md) for the exact scope boundary.
> - *Checked by computer outside Lean:* `code/verify_m3_exact_rational.py` uses 100% pure `fractions.Fraction` arithmetic and `collections.Counter` multiset conservation (zero floating-point arithmetic in any bound or packing) to certify continuum-wide pullout subsets and composite-cofactor intervals for the $5$-factor and $3$-factor theorems in Part II.
> - *External dependency isolation:* **Part II** (Theorems 1.4, 1.6, 1.7, Corollary 1.5, Proposition 5.1) relies **exclusively on published references** (Bombieri 1965, 1966; Heath-Brown 1982; Shiu 1980; Maynard III, *Mem. Amer. Math. Soc.* 2025). **Part I** (Theorems 1.1–1.2, Proposition 2.1) relies on **one unrefereed arXiv preprint**: A. Pascadi (`arXiv:2505.00653v2`, 2025, Propositions 3.3 and 3.7, Kim–Sarnak $\theta_{\max} \le 7/32$), substituted into Maynard I (*Mem. Amer. Math. Soc.* 2025, Section 15).
> - *Not yet checked by human peer reviewers:* **No human analytic number theorist has independently peer-reviewed the analytic proof body.** Automated adversarial reviewers can still share blind spots—especially in subtle interchanges, uniformity of implied constants, or external citation edge cases.
>
> **Open invitation.** Mathematicians, formalization researchers, and skeptical readers are warmly invited to audit, critique, or build on any part of this work. Please report suspected errors, gaps, or unclear steps through [GitHub Issues](https://github.com/wmyung/primes-in-ap-large-moduli/issues)—a concrete pointer (theorem, equation, or line number) is the single most valuable contribution you can offer.

---

## Plain-Language Overview (What Is This About?)

Take all prime numbers up to a huge number $x$ and sort them by their remainder when divided by a modulus $q$. Aside from remainders that share a common factor with $q$, primes appear to split almost evenly across all $\varphi(q)$ allowed remainders.

- The **Bombieri–Vinogradov theorem (1965)** proves that this equidistribution holds *on average* over all moduli $q$ up to roughly $x^{1/2}$ (with arbitrary polylogarithmic precision $O_A(x/(\log x)^A)$). Remarkably, even the **Generalized Riemann Hypothesis** gets stuck at the same $x^{1/2}$ threshold.
- The **Elliott–Halberstam conjecture** predicts that this average equidistribution should hold all the way up to $x^\theta$ for every $\theta < 1$. Breaking $\theta = 1/2$ unconditionally is one of the deepest problems in analytic number theory.

**We do NOT prove the full Elliott–Halberstam conjecture.** Instead, building directly on James Maynard's 2025 *Memoirs of the AMS* papers (Maynard I & III) and Alexandru Pascadi's 2025 spectral large sieve preprint, this working preprint pushes the unconditional frontier past $\theta = 1/2$ on two fronts where the modulus $q$ has nontrivial factorization:

1. **Part I — Fixed remainder $a$ (like $p \equiv 1 \pmod q$):**
   We push the unconditional smooth-modulus exponent for full primes with absolute values $|\Delta|$ from $11/21 \approx 0.5238$ (Maynard I) and $21/40 = 0.5250$ (Stadlmann, whose constants are uniform in $a$) up to **$10/19 - \varepsilon$** ($\frac{10}{19} \approx 0.52632$). We also remove smoothness completely: an explicit $3$-factor family $q = p_1 p_2 q_0$ (with completely arbitrary $q_0$) beats $21/40$ at $\theta_0 = 0.5255$ while covering **more than $0.60\%$ of all integers** up to $x^{0.5255}$.
2. **Part II — Worst-case remainder $\sup_{(a,q)=1}$ chosen independently for every $q$:**
   Here an adversary may pick the worst possible remainder $a(q)$ for every single modulus $q$. We lower the $4$-factor Type II length floor from $3/8$ (Maynard III) down to **$1/4 + 33.5\delta + O(\varepsilon)$**, and introduce a two-phase 2D kernel-vector engine (handling surviving coprimality indicators via exact inclusion-exclusion and shifted 1D Poisson summation). Together, these prove full uniform-in-$a$ equidistribution with arbitrary $O_A(x/(\log x)^A)$ error up to **$x^{1/2 + 10^{-3}}$** on $x^{6\times 10^{-5}}$-smooth moduli, as well as on two explicit zero-smoothness, pin-free $5$-factor families ($q = p_1 p_2 p_3 p_4 q_0$, arbitrary $q_0$) with strictly positive asymptotic lower density.

For a gentle, non-technical walkthrough (in **English and Korean / 한국어 요약**), see **[`EXPLAINER.md`](EXPLAINER.md)**.

---

## Summary of Main Theorems (`v1.0.1`)

For $f \in \{\mathbf{1}_{\mathbb{P}}, \Lambda\}$, modulus $q \ge 1$, and $(a, q) = 1$, define
$$\Delta(f; x; q, a) := \sum_{\substack{n \le x \\ n \equiv a \pmod q}} f(n) - \frac{1}{\varphi(q)}\sum_{\substack{n \le x \\ (n, q) = 1}} f(n).$$

### Part I — Fixed-$a$ Full-Prime $|\Delta|$ Beyond $21/40$
- **Theorem 1.1 (Smooth Moduli $\theta = \frac{10}{19} - \varepsilon$):** For fixed $a \in \mathbb{Z}\setminus\{0\}$, $\varepsilon \in (0, 1/50]$, $\eta = \varepsilon/10^5$, and every $A > 0$:
  $$\sum_{\substack{q \le x^{10/19 - \varepsilon} \\ P^+(q) \le x^\eta,\; (q, a) = 1}} |\Delta(f; x; q, a)| \ll_{a, A, \varepsilon} \frac{x}{(\log x)^A} \qquad (f \in \{\mathbf{1}_{\mathbb{P}}, \Lambda\}).$$
  *(Note: Stadlmann's Theorem 1 has implied constants uniform in $a$ via pure Deligne/$q$-vdC, whereas Theorems 1.1–1.2 inherit fixed-$a$ implied constants $\ll_{a,A,\varepsilon}$ from Kuznetsov/spectral large sieves and therefore do not directly improve bounded prime gaps $H_m$.)*
- **Theorem 1.2 (Zero-Smoothness Pin-Free $3$-Factor & $4$-Factor Hierarchy):**
  - Explicit pin-free zero-smoothness $3$-factor family $\mathcal{Q}_3^{\mathrm{fix}}(x)$ at $\theta_0 = 0.5255 > 21/40$ ($I_1 = [0.0062, 0.0078]$, $I_2 = [0.0450, 0.0470]$, arbitrary cofactor $q_0$ avoiding $I_1 \cup I_2$, spanning $x^{0.4707} \ll q_0 \ll x^{0.4743}$ on upper-scale moduli $q \asymp x^{0.5255}$) with **asymptotic lower density $\ge \frac{15568}{2557035} > 6.0\times 10^{-3} = 0.60\%$**.
  - Positive-width zero-smoothness achievability for $k = 3$ ($\theta_3 - \varepsilon = 81/154 - \varepsilon$, where $81/154 \approx 0.525974$) and $k = 4$ ($\theta_4 - \varepsilon = 571/1085 - \varepsilon$, where $571/1085 \approx 0.526267$), plus model-level sharpness $\theta \le \theta_k$ when $P^-(q_0) > x^{(4-7\theta)/5}$.

### Part II — Full Uniform-in-$a$ ($\sup_{(a,q)=1}$ Inside $\sum_q$) Beyond $1/2$
- **Theorem 1.4 (`BR03` — $4$-Factor Uniform-in-$a$ Type II Down to $L = \frac{1}{4} + 33.5\delta + O(\varepsilon)$):** Pre-Poisson $u_a \pmod{q_a}$ Cauchy–Schwarz on $\mathscr{A}_6'$ with exact single squarefull extraction, pointwise $2 \leftrightarrow 3$ Ramanujan swap, and support-restricted bijective $(m, j_2)$ cancellation lowers the uniform-in-$a$ Type II floor from Maynard III's $3/8$ down to $L = \frac{1}{4} + 33.5\delta + O(\varepsilon)$.
- **Corollary 1.5 (Self-Contained $3$-Factor `SecondProp+`):** Uniform-in-$a$ $3$-factor Type II down to $L = \frac{1}{3} + 12\delta + O(\varepsilon)$ for $1$-bounded weights $|\gamma_{q_1,q_2,q_3}| \le 1$.
- **Proposition 5.1 (`BR02` — Two-Phase Kernel-Vector 2D Engine):** 2D kernel-vector Weyl–van der Corput ($A^{s_1}$) coupled with exact inclusion-exclusion and uniform shifted 1D Poisson summation on surviving coprimality indicators doubles both $A$-bin ($\nu/2 \to \nu$) and $B$-bin ($\nu \to 2\nu$) capacities across $\nu \in [0.16, 0.51]$.
- **Theorem 1.6 (Smooth Moduli $\mathrm{EH}(\frac{1}{2} + 10^{-3})$):** Unconditional uniform-in-$a$ equidistribution for full $\Lambda$ and $\mathbf{1}_{\mathbb{P}}$ with arbitrary polylogarithmic error $O_A(x/(\log x)^A)$ up to $x^{0.501}$ on $x^{6\times 10^{-5}}$-smooth moduli (via Zero-Type-III Heath–Brown $K = 5$ collapse).
- **Theorem 1.7 (Pin-Free Zero-Smoothness $5$-Factor Families & Balanced $m = 3$ $\tau_4$):**
  - **Family A ($\delta_0 = 5\times 10^{-5}$):** lower density $> 6.28\times 10^{-11}$; pure $5$-prime PNT coefficient $> 1.89\times 10^{-10}$;
  - **Family B ($\delta_0 = 2\times 10^{-4}$):** lower density $> 1.02\times 10^{-13}$; pure $5$-prime PNT coefficient $> 3.04\times 10^{-13}$;
  - **Balanced $m = 3$ $\tau_4$ Corollary:** pin-free $3$-factor family at $\delta_0 = 1.5\times 10^{-3}$ with lower density $> 1.55\times 10^{-5}$.

---

## Honest Remaining Obstructions Toward Full Classical Elliott–Halberstam

1. **Prime moduli $q = p$:** Neither Part I nor Part II handles unfactored prime moduli beyond $\theta = 1/2$ (blocked by the balanced $4$-factor $(1/4)^4$ wall for fixed $a$ and by $\chi_{p_0}$ saturation for uniform $a(p)$).
2. **All $\theta < 1$:** Pushing fixed-$a$ smooth $|\Delta|$ beyond $10/19$ (toward $9/17$) requires improving Maynard I Section 16; pushing uniform-$a$ substantially beyond $0.501$ requires breaking the $q_b \ge 12 s$ scaling in Theorem 1.4.

---

## Repository Structure & Quick Verification

```text
.
├── EXPLAINER.md                         # Plain-language guide (English + 한국어 요약)
├── paper/
│   ├── primes_ap_large_moduli.tex       # Full LaTeX source (amsart)
│   └── primes_ap_large_moduli.pdf       # Compiled PDF preprint
├── lean/
│   ├── README.md                        # Exact module/theorem map & scope boundary
│   ├── lean-toolchain                   # leanprover/lean4:v4.20.0
│   ├── lakefile.toml / lake-manifest.json # Pinned Mathlib v4.20.0
│   ├── PrimesLargeModuli.lean           # Root library module
│   ├── AxiomCheck.lean                  # #print axioms audit for all 16 theorems
│   └── PrimesLargeModuli/
│       ├── M3FixedCert.lean             # 7 exported theorems (Part I)
│       └── M3UniformCert.lean           # 9 exported theorems (Part II)
├── code/
│   └── verify_m3_exact_rational.py      # Pure-Fraction continuum certifier (0 floats)
├── docs/
│   ├── PROOF_M3_FIXED_10_19.md          # Audited proof archive (Part I)
│   ├── PROOF_M3_UNIFORM_2D_QA.md        # Audited proof archive (Part II)
│   └── CHECKPOINT_LEDGER.md             # Cross-model verification & milestone ledger
├── CITATION.cff
├── .zenodo.json
└── LICENSE
```

### Verify Locally
1. **Exact Rational Continuum Certifier (Python 3, stdlib only, ~0.01s):**
   ```bash
   python3 -B code/verify_m3_exact_rational.py
   ```
2. **Lean 4 Real-Algebraic Certificates (`v4.20.0` + Mathlib `v4.20.0`):**
   ```bash
   cd lean
   lake exe cache get   # optional: download prebuilt Mathlib oleans
   lake build
   lake env lean AxiomCheck.lean
   ```
3. **Recompile Preprint PDF (`pdflatex`):**
   ```bash
   cd paper
   pdflatex -interaction=nonstopmode primes_ap_large_moduli.tex
   pdflatex -interaction=nonstopmode primes_ap_large_moduli.tex
   pdflatex -interaction=nonstopmode primes_ap_large_moduli.tex
   ```

---

## Citation

If you refer to this working preprint, explainer, exact rational certifier, or Lean 4 formalization, please cite the Zenodo archive (see also [`CITATION.cff`](CITATION.cff)):

- **Concept DOI (all versions):** [`10.5281/zenodo.24753125`](https://doi.org/10.5281/zenodo.24753125)
- **Version `v1.0.1` DOI:** [`10.5281/zenodo.24753126`](https://doi.org/10.5281/zenodo.24753126)

```bibtex
@misc{myung2026primes_large_moduli,
  author       = {Myung, Woojae},
  title        = {Primes in Arithmetic Progressions to Large Moduli Beyond 21/40 (Fixed Residue) and Beyond 1/2 with Uniform Residue Classes},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.1},
  doi          = {10.5281/zenodo.24753125},
  url          = {https://doi.org/10.5281/zenodo.24753125}
}
```

---

## License

- **Code & Lean 4 formalization (`code/`, `lean/`):** MIT License (see [`LICENSE`](LICENSE)).
- **Manuscript, explainer, & proof archives (`paper/`, `EXPLAINER.md`, `docs/`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
