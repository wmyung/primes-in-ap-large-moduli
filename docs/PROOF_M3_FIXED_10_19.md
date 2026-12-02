# Milestone M3 — Track 1 (`BR01`, V2): Unconditional Fixed-$a$ Equidistribution of Primes in Arithmetic Progressions with Absolute Values to Smooth Moduli Beyond $21/40$ ($\theta = \frac{10}{19} - \varepsilon$) and Zero-Smoothness $3$-Factor / $4$-Factor Moduli ($\frac{81}{154} - \varepsilon$, $\frac{571}{1085} - \varepsilon$)

**Status**: Complete, unconditional proof (V2 — closing EVERY finding from Codex CLI Round-1 and Claude Opus Round-1, including inline Siegel–Walfisz verification for `VBounds` subproducts, inline extension of `lmm:KRough` to $1 \le M < y_1$, `-480 ε₁` margin on `(P3)–(P4)` yielding $x^{-15\varepsilon_1} < x^{-14\varepsilon_1}$, exact $z_0 = x^{1/(\log\log x)^3}$, dyadic $\eta = \varepsilon / 10^5$ with $> 4\eta_{\mathrm{int}}$ certified width, average prime-power bound for $\Lambda$, and universal strict-margin positive-width achievability for both $k = 3$ and $k = 4$).

**Verification Architecture (Honest Boundary Between Analytic Proofs and Machine Certificates)**:
- **Analytic Proofs (this document, §§1–4)**: Establish all spectral/Kuznetsov substitutions (`Proposition 1.1`), Siegel–Walfisz on `VBounds` subproducts (`Lemma 2.1`), upgraded `VBounds` without `lmm:SmallTypeII`'s $11/21$ cap (`Lemma 2.2`), extension of `lmm:KRough` to $1 \le M < y_1$ (`Lemma 2.3`), dyadic reductions, greedy smooth splitting, prime-power average errors, and Mertens asymptotic lower density counts.
- **Lean 4 Real-Algebraic Certificate (`M3FixedCert.lean`, Mathlib `v4.20.0`, 0 errors, 0 warnings, 0 `sorry`, default heartbeats, standard axioms `[propext, Classical.choice, Quot.sound]` only)**: Machine-checks ONLY the real-algebraic/rational exponent inequalities, universal strict-margin divisor ladders, and exact rational asymptotic lower density bounds (with zero grid sampling). It does **not** formalize primes, Siegel–Walfisz, Pascadi's spectral large sieve, or Maynard I's analytic sieve decompositions.

**Primary Verified arXiv Sources (referenced by arXiv LaTeX source filenames below)**:
- **Maynard I**: J. Maynard, *Primes in arithmetic progressions to large moduli I: Fixed residue classes*, *Mem. Amer. Math. Soc.* **306** (2025), no. 1542 (`arXiv:2006.06572`; `Fixed.tex` in the arXiv source bundle).
- **Pascadi (2025)**: A. Pascadi, *On the exponents of distribution of primes and smooth numbers* (`arXiv:2505.00653v2`; `main.tex` in the arXiv source bundle, Propositions 3.3 & 3.7, Kim–Sarnak $\theta_{\max} \le 7/32$).
- **Stadlmann (2025)**: J. Stadlmann, *On primes in arithmetic progressions and bounded gaps between many primes*, *Adv. Math.* **468** (2025), 110190 (`arXiv:2309.00425v3`; `Primes_in_arithmetic_progressions.tex` in the arXiv source bundle).

---

## 0. Main Results, Literature Comparison & Honest Scope

For $f \in \{\mathbf{1}_{\mathbb{P}}, \Lambda\}$, modulus $q \ge 1$, and $(a, q) = 1$, define
$$\Delta(f; x; q, a) := \sum_{\substack{n \le x \\ n \equiv a \pmod q}} f(n) - \frac{1}{\varphi(q)} \sum_{\substack{n \le x \\ (n, q) = 1}} f(n).$$

### Theorem M3-A1 (Fixed-$a$ Smooth-Moduli $|\Delta|$ Exponent $\theta = \frac{10}{19} - \varepsilon$ for Full $\mathbf{1}_{\mathbb{P}}$ and $\Lambda$)
Let $a \in \mathbb{Z} \setminus \{0\}$ be a fixed nonzero integer, let $\varepsilon \in (0, 1/50]$, and let $A > 0$. Set $\eta := \varepsilon / 100000$. Then for all $x \ge 2$,
$$\sum_{\substack{q \le x^{10/19 - \varepsilon} \\ P^+(q) \le x^\eta,\; (q, a) = 1}} \left|\Delta(\mathbf{1}_{\mathbb{P}}; x; q, a)\right| \ll_{a, A, \varepsilon} \frac{x}{(\log x)^A}, \qquad \sum_{\substack{q \le x^{10/19 - \varepsilon} \\ P^+(q) \le x^\eta,\; (q, a) = 1}} \left|\Delta(\Lambda; x; q, a)\right| \ll_{a, A, \varepsilon} \frac{x}{(\log x)^A}.$$

### Theorem M3-A2 (Zero-Smoothness $k$-Factor Hierarchy & $> 0.60\%$ Asymptotic Lower Density $3$-Factor Family Beyond $21/40$)
For integers $k \ge 2$, set $S_{k-1} := \frac{7^{k-1} - 1}{6}$ and $\theta_k := \frac{10 S_{k-1} + 1}{19 S_{k-1} + 2}$, so
$$\theta_2 = \frac{11}{21} = 0.523809\dots, \qquad \theta_3 = \frac{81}{154} = 0.525974\dots, \qquad \theta_4 = \frac{571}{1085} = 0.526267\dots, \qquad \lim_{k\to\infty} \theta_k = \frac{10}{19} = 0.526315\dots.$$
1. **Explicit Pin-Free Zero-Smoothness $3$-Factor Family Beyond $21/40 = 0.525$:** Set $\theta_0 := 0.5255$ ($> 21/40$), $I_1 := [0.0062, 0.0078]$, $I_2 := [0.0450, 0.0470]$, and define
   $$\mathcal{Q}_3^{\mathrm{fix}}(x) := \Bigl\{ q = p_1 p_2 q_0 \le x^{0.5255} \;:\; p_1, p_2 \text{ prime},\; \log_x p_1 \in I_1,\; \log_x p_2 \in I_2,\; q_0 \ge 1,\; \forall\, p \mid q_0,\; \log_x p \notin I_1 \cup I_2 \Bigr\}.$$
   *(ZERO smoothness restriction on $q_0$, which spans $x^{0.4707} \ll q_0 \ll x^{0.4743}$ on upper-scale moduli $q \asymp x^{0.5255}$; ZERO linear log-sum pins!)* Then for every fixed $a \in \mathbb{Z}\setminus\{0\}$ and every $A > 0$:
   $$\sum_{\substack{q \in \mathcal{Q}_3^{\mathrm{fix}}(x) \\ (q, a) = 1}} |\Delta(\mathbf{1}_{\mathbb{P}}; x; q, a)| \ll_{a, A} \frac{x}{(\log x)^A}, \qquad \sum_{\substack{q \in \mathcal{Q}_3^{\mathrm{fix}}(x) \\ (q, a) = 1}} |\Delta(\Lambda; x; q, a)| \ll_{a, A} \frac{x}{(\log x)^A},$$
   and $\mathcal{Q}_3^{\mathrm{fix}}(x)$ has **strictly positive asymptotic lower density exceeding $0.60\%$ among integers $\le x^{0.5255}$**:
   $$\liminf_{x \to \infty} \frac{|\mathcal{Q}_3^{\mathrm{fix}}(x)|}{x^{0.5255}} = \liminf_{x \to \infty} \frac{|\mathcal{Q}_3^{\mathrm{fix}}(x) \cap (x^{1/2}, x^{0.5255}]|}{x^{0.5255}} > 6.0 \times 10^{-3} = 0.60\%.$$
2. **Strict Positive-Width Achievability for $k = 3$ ($\frac{81}{154} - \varepsilon$) and $k = 4$ ($\frac{571}{1085} - \varepsilon$), and Model-Level Sharpness:**
   - For every $\varepsilon \in (0, 5\times 10^{-5}]$ (when $k = 3$) and every $\varepsilon \in (0, 5\times 10^{-6}]$ (when $k = 4$), taking pairwise-disjoint positive-width prime intervals $I_j$ of width $w = \varepsilon / 2000$ near $7^{j-1}(10 - 19\theta_0)$ ($1 \le j \le k - 1$) and arbitrary cofactors $q_0$ avoiding $\bigcup_{j=1}^{k-1} I_j$ produces an explicit pin-free zero-smoothness family $\mathcal{Q}_k^{\mathrm{fix}}(x; \varepsilon)$ of strictly positive asymptotic lower density satisfying fixed-$a$ $\mathrm{EH}(\theta_k - \varepsilon)$ with $|\Delta|$ and $O_{a, A, \varepsilon}(x/(\log x)^A)$ error ($\frac{81}{154} - \varepsilon$ for $k = 3$, $\frac{571}{1085} - \varepsilon$ for $k = 4$).
   - **Model-Level Upper Bound (when $P^-(q_0) > x^{(4-7\theta)/5}$):** Within the upgraded Maynard I ladder (`Prop 8.2` + `Prop 12.2` + `Upgraded Prop 12.1`), if $q = p_1 \cdots p_{k-1} q_0 \sim x^\theta$ ($\theta \ge 1/2$) satisfies $P^-(q_0) > x^{(4-7\theta)/5}$ (which holds automatically for $k \in \{2, 3, 4\}$ whenever $q$ is a product of $k$ ordered primes $p_1 \le \dots \le p_{k-1} \le q_0$, since $q_0 \ge q^{1/k} \ge x^{1/8} > x^{0.10} \ge x^{(4-7\theta)/5}$), then necessarily $\theta \le \theta_k$ (in particular, $4$-prime moduli in this ladder stop strictly below $10/19$ at $571/1085$). *(This upper bound does not apply to arbitrary composite $q_0$ whose own small prime factors may lie in those windows.)*

### Honest Literature Comparison & Scope Clarification
| Result | Target Function | Weight / Sign | Residue $a$ Dependence | Modulus Class | Exponent $\theta$ |
|---|---|---|---|---|---|
| Bombieri–Vinogradov (1965) | Full $\mathbf{1}_{\mathbb{P}}/\Lambda$ | Full $|\Delta|$ | Uniform $\sup_{(a,q)=1}$ | ALL moduli (incl. primes) | $1/2$ |
| Maynard I (*Mem. AMS* 2025, `2006.06572`) | Full $\mathbf{1}_{\mathbb{P}}/\Lambda$ | Full $|\Delta|$ | **Fixed $a \neq 0$** ($\ll_{a,A,\varepsilon}$) | $2$-factor convenient divisor | $11/21 = 0.52381$ |
| Stadlmann (*Adv. Math.* 2025, `2309.00425`) | Full $\mathbf{1}_{\mathbb{P}}/\Lambda$ | Full $|\Delta|$ | **Uniform over $a$ outside $\sum_q$** ($\ll_{A,\varepsilon}$) | Squarefree $x^\delta$-smooth | $21/40 = 0.52500$ |
| Pascadi (`2505.00653`, 2025) | Full $\mathbf{1}_{\mathbb{P}}/\Lambda$ | **Signed** triply-well-factorable (NO $|\Delta|$) | Fixed $a$ | Triply-well-factorable | $5/8 = 0.62500$ (signed) |
| **Theorem M3-A2 ($k = 3$, Zero-Smoothness)** | **Full $\mathbf{1}_{\mathbb{P}}/\Lambda$** | **Full $|\Delta|$** | **Fixed $a \neq 0$** ($\ll_{a,A,\varepsilon}$) | **Zero-smoothness $3$-factor** ($> 0.60\%$ lower density at $0.5255$) | **$81/154 - \varepsilon = 0.52597$** |
| **Theorem M3-A2 ($k = 4$, Zero-Smoothness)** | **Full $\mathbf{1}_{\mathbb{P}}/\Lambda$** | **Full $|\Delta|$** | **Fixed $a \neq 0$** ($\ll_{a,A,\varepsilon}$) | **Zero-smoothness $4$-factor** | **$571/1085 - \varepsilon = 0.52627$** |
| **Theorem M3-A1 (Smooth Moduli)** | **Full $\mathbf{1}_{\mathbb{P}}/\Lambda$** | **Full $|\Delta|$** | **Fixed $a \neq 0$** ($\ll_{a,A,\varepsilon}$) | **$x^\eta$-smooth moduli** | **$10/19 - \varepsilon = 0.52632$** |

> **Critical Honesty Note**: Unlike Stadlmann's Theorem 1 (`2309.00425`, implied constant $\ll_{A,\varepsilon}$ uniform in $a$ via pure Deligne/$q$-van der Corput), Theorems M3-A1 and M3-A2 inherit fixed-$a$ implied constants $\ll_{a, A, \varepsilon}$ from the Kuznetsov/spectral large sieve in Maynard I §§15 and 18 (so they do **not** directly improve bounded gaps between primes $H_m$, which require CRT-varying $a \pmod q$). They strictly improve the **fixed-$a$ full-prime $|\Delta|$** exponent (the exact classical Elliott–Halberstam form in `GOAL.md`) on smooth moduli beyond $11/21$ and $21/40$ to $10/19 - \varepsilon$, and remove smoothness completely on $3$-factor ($81/154 - \varepsilon$) and $4$-factor ($571/1085 - \varepsilon$) moduli.

---

## 1. Upgraded Proposition 12.1 (Pascadi Prop. 3.7 Inside Maynard I Section 15)

**Proposition 1.1 (Upgraded Maynard I `Proposition 12.1` — Kim–Sarnak $7/32$ Spectral Upgrade).**
Let $a \in \mathbb{Z}\setminus\{0\}$, $A > 0$, $\varepsilon_1 > 0$. Let $M N \asymp x$, $Q_1, Q_2 \ge 1$, and let $\alpha_n, \beta_m$ be complex sequences with $|\alpha_n| \le \tau(n)^{B_0}$, $|\beta_m| \le \tau(m)^{B_0}$ such that $\alpha_n$ is supported on **$P^-(n) > z_0 := x^{1/(\log\log x)^3}$** (`Fixed.tex` lines 748, 2139) and satisfies the Siegel–Walfisz condition (`Fixed.tex` eq. `(eq:SiegelWalfisz)`, line 761). Suppose:
$$\begin{aligned}
Q_1 Q_2 &< x^{1/2 - 4\varepsilon_1} N^{1/2}, & Q_1 &< N x^{-\varepsilon_1}, & N Q_1 Q_2 &< x^{1 - \varepsilon_1}, \\
Q_1 Q_2 &< x^{2/3 - \varepsilon_1}, & Q_1 Q_2^2 N &< x^{2 - 2\varepsilon_1}, & &
\end{aligned} \tag{1.1}$$
and the **four Kim–Sarnak upgraded spectral bounds**:
$$\begin{aligned}
N^6 Q_1^3 Q_2^2 &< x^{2 - 15\varepsilon_1}, & \text{(P1)} \\
N^6 Q_1^3 Q_2^4 &< x^{3 - 15\varepsilon_1}, & \text{(P2)} \\
N^{75} Q_1^{48} Q_2^{39} &< x^{32 - 480\varepsilon_1}, & \text{(P3)} \\
N^{75} Q_1^{48} Q_2^{71} &< x^{48 - 480\varepsilon_1}. & \text{(P4)}
\end{aligned} \tag{1.2}$$
Then
$$\sum_{q_1 \sim Q_1} \sum_{\substack{q_2 \sim Q_2 \\ (q_1 q_2, a) = 1}} \left|\sum_{n \sim N} \alpha_n \sum_{m \sim M} \beta_m \left(\mathbf{1}_{m n \equiv a \pmod{q_1 q_2}} - \frac{\mathbf{1}_{(m n, q_1 q_2) = 1}}{\varphi(q_1 q_2)}\right)\right| \ll_{a, A, B_0, \varepsilon_1} \frac{x}{(\log x)^A}.$$

### Proof of Proposition 1.1 (Verbatim Replacement in `Fixed.tex` §15)
Follow `Fixed.tex` Section 15 (`Proof of Proposition \ref{prpstn:Fouvry}`, lines 3330–3345, and `Lemma \ref{lmm:FouvryEstimate}`, lines 3182–3320) verbatim, keeping Maynard's §15 notation $Q := Q_1 D = Q_1 x^{o(1)}$ and $R := Q_2 / D = Q_2 x^{-o(1)}$ (where `Lemma \ref{lmm:RoughModuli}` ensures $D \le y_0 = x^{1/\log\log x} = x^{o(1)}$).
- **Auxiliary conditions**: Dispersion (`prpstn:GeneralDispersion`, using $P^-(n) > z_0 = x^{1/(\log\log x)^3}$) requires $Q_1 < N x^{-\varepsilon_1}$; $\mathscr{E}_1 = 0$ ($H_1 < 1$) requires $N Q_1 Q_2 < x^{1 - \varepsilon_1}$; `lmm:Simplification` (`eq:CrudeSize`/`eq:CrudeSize2`, lines 3065–3066) requires $Q_1 Q_2 < x^{2/3 - \varepsilon_1}$ and $Q_1 Q_2^2 N < x^{2 - 2\varepsilon_1}$; and the diagonal $\mathscr{F}_{\ell = 0}$ (`eq:FouvryCond2`, line 3257) requires $Q_1 Q_2 < x^{1/2 - 4\varepsilon_1} N^{1/2}$. All five hold by (1.1).
- **Off-diagonal $\mathscr{F}_{\ell \neq 0}$ (`Fixed.tex` eq. `(eq:FouvryOffDiag)`, line 3262)**: Splitting $\ell \in \mathbb{Z}\setminus\{0\}$ by sign ($\ell > 0, \ell < 0$) and into $O(\log x)$ dyadic ranges $|\ell| \sim L$ ($1/2 \le L \ll_a R^2 N^3 (\log x)^2 / M \asymp_a R^2 N^4 (\log x)^2 / x$), and inserting the smooth bump $\psi_0(|\ell|/L)$ (which equals $1$ on $[L, 2L]$ and is supported on $[L/2, 5L/2]$, absorbed into the 3-variable smooth weight $G(r_1, r_2, |\ell|) := \psi_0(r_1/R)\psi_0(r_2/R)\psi_0(|\ell|/L)$), we must bound
  $$\mathscr{F}_{\ell \neq 0}^{\pm}(L) := \sum_{\substack{s \sim S,\; t \sim T \\ (s, t) = 1}} \sum_{\ell \sim L} b_{\pm \ell, s, t} \sum_{\substack{r_1, r_2 \\ (s r_1, r_2 t) = 1}} G(r_1, r_2, \ell) e\!\left(\pm \ell \frac{\overline{s r_1}}{r_2 t}\right) \tag{1.3}$$
  by $\ll R^2 N^4 / (Q x^{4\varepsilon_1})$ (`Fixed.tex` line 3312), where $S, T \asymp N^2$ and `Fixed.tex` eq. `(eq:bBound)` (line 3305) proves
  $$\|b\|_2^2 \ll x^{\varepsilon_1} \frac{Q R^4 N^6}{x^2}. \tag{1.4}$$
- **Squaring target**: Dividing $(R^2 N^4 / (Q x^{4\varepsilon_1}))^2$ by $\|b\|_2^2 \ll x^{\varepsilon_1} Q R^4 N^6 / x^2$ gives required bound $x^{-9\varepsilon_1} \cdot x^2 N^2 / Q^3$; conservatively (matching `Fixed.tex` line 3316's room for $x^{o(1)}$ and $D = x^{o(1)}$), it suffices to prove
  $$\frac{|\mathscr{F}_{\ell \neq 0}^{\pm}(L)|^2}{\|b\|_2^2} \ll x^{-14\varepsilon_1} \cdot \frac{x^2 N^2}{Q^3} \qquad (Q = Q_1 x^{o(1)},\; R = Q_2 x^{-o(1)}). \tag{1.5}$$
- **Application of Pascadi Proposition 3.7 (`arXiv:2505.00653v2`, `main.tex` lines 556–583)**:
  Replacing 1982 Deshouillers–Iwaniec Theorem 12 (`Fixed.tex` line 3270, which used $\theta_{\max} = 1/2$ and produced the bottleneck $N^3 Q^3 R^3 < x^{2 - 14\varepsilon_1}$ on line 3316), apply Pascadi Proposition 3.7 with Proposition 3.3 (`main.tex` line 480, $Y = 1$):
  1. *Exact parameter dictionary*: $(r, s, n, d, c)_{\text{Pascadi}} := (s, t, |\ell|, r_1, r_2)_{\text{Maynard}}$ with scales $R_p = S \asymp N^2 \ge 1/2$, $S_p = T \asymp N^2 \ge 1/2$, $N_p = L \ge 1/2$ ($L \ll_a R^2 N^4 x^{o(1)}/x$), $C_p = D_p = R \gg 1$, and $w_{r, s} \equiv 1$.
  2. *Smooth weight ($Z = 1$)*: $G(r_1, r_2, \ell) = \psi_0(r_1/R)\psi_0(r_2/R)\psi_0(\ell/L)$ is independent of $(s, t)$, supported in $[R/2, 5R/2]^2 \times [L/2, 5L/2]$, with $\|G^{(i, j, k)}\|_\infty \ll_{i, j, k} R^{-i-j} L^{-k}$, so $Z = 1$.
  3. *Coprimality*: `Fixed.tex` line 3231 gives $(s, t) = 1$ (explicitly used on line 3282), and the inner sum restricts to $(s r_1, r_2 t) = 1 \iff (r d, s c) = 1$.
  4. *General sequence ($Y = 1$)*: Pascadi Proposition 3.3 (`main.tex` line 480) applies to **arbitrary** complex sequences $a_{n, r, s} := b_{\pm \ell, s, t}$ with $A_{r, s} = \|b_{\cdot, s, t}\|_2$ and $Y = 1$, giving $\|w_{r, s} A_{r, s}\|_2 = \|b\|_2$.
  5. *Kim–Sarnak exponent*: In `2505.00653/main.tex` lines 455–459, $\theta_{\max} := \sup_f \sqrt{\max(0, 1 - 4\lambda_f)} \le 7/32$ (Kim–Sarnak) appears directly on $(1 + \frac{C_p^2}{R_p^2 S_p Y})^{\theta_{\max}}$ in Proposition 3.7 (`main.tex` line 580).
  Substituting into Pascadi Proposition 3.7 gives:
  $$\begin{aligned}
  \frac{|\mathscr{F}_{\ell \neq 0}^{\pm}(L)|^2}{\|b\|_2^2}
  &\ll x^{o(1)} \left[ D_p^2 N_p R_p + \left(1 + \frac{C_p^2}{R_p^2 S_p}\right)^{7/32} C_p S_p (C_p + D_p R_p)(R_p S_p + N_p) \right] \\
  &\ll_a x^{o(1)} \left[ \frac{R^4 N^6}{x} + \left(1 + \frac{R^2}{N^6}\right)^{7/32} \left(R^2 N^8 + \frac{R^4 N^8}{x}\right) \right].
  \end{aligned} \tag{1.6}$$
  Since $R^4 N^6 / x \le R^4 N^8 / x$, expanding the four remaining branches against the squared target $x^{2 - 15\varepsilon_1} N^2 / Q^3$ (strictly stronger than $x^{2 - 14\varepsilon_1} N^2 / Q^3$ in (1.5)!) yields (`M3FixedCert.m3_pascadi_prop12_1_algebra`):
  - $R^2 N^8 \le x^{2 - 15\varepsilon_1} N^2 / Q^3 \iff N^6 Q^3 R^2 \le x^{2 - 15\varepsilon_1}$ `(P1)`,
  - $R^4 N^8 / x \le x^{2 - 15\varepsilon_1} N^2 / Q^3 \iff N^6 Q^3 R^4 \le x^{3 - 15\varepsilon_1}$ `(P2)`,
  - $(R^2 / N^6)^{7/32} R^2 N^8 \le x^{2 - 15\varepsilon_1} N^2 / Q^3 \iff N^{75} Q^{48} R^{39} \le x^{32 - 480\varepsilon_1}$ `(P3)`,
  - $(R^2 / N^6)^{7/32} R^4 N^8 / x \le x^{2 - 15\varepsilon_1} N^2 / Q^3 \iff N^{75} Q^{48} R^{71} \le x^{48 - 480\varepsilon_1}$ `(P4)`.
  (At $N = x^{1/7}$, `(P3)` and `(P4)` intersect at $Q R = x^{361/672} = x^{0.537202\dots}$, completely removing Maynard I's `11/21` cap on `Proposition 12.1`!) This proves **Proposition 1.1**. $\square$

---

## 2. Analytic Bridges (`Lemmas 2.1–2.3`) & Proof of Theorem M3-A1 ($\theta = \frac{10}{19} - \varepsilon$)

Before assembling Theorem M3-A1, we explicitly discharge the three analytic bridges needed beyond Maynard I's `11/21` statements:

### Lemma 2.1 (Siegel–Walfisz on Every Separated `VBounds` Subproduct)
In Maynard I's proof of `prpstn:VBounds` (`Fixed.tex` lines 2304–2316), after dyadic dissection $d \sim D, e \sim E, p \sim P$ ($D, E, P \le z_1 := x^{1/7 + 10\varepsilon_1}$), separation via `lmm:Separation`, subdividing $\mathcal{I}_3 \subseteq [P, 2P]$ into $O((\log x)^C)$ subintervals $[P', P' + P/(\log x)^C]$, and replacing $P^-(d), P^-(n) \ge p$ by $\ge P'$ via `lmm:SmallSets` (line 2314), suppose we are in any of the four Buchstab invocations of `prpstn:VBounds` (`Fixed.tex` lines 1926, 2040, 2052, 2064), where every surviving term satisfies $d e \le y_1 < d e p$ and $P^-(d), P^-(e), P^-(p) \ge z_0 := x^{1/(\log\log x)^3}$ (with $y_1 = x^{1 - \frac{15}{8}\theta - 20\varepsilon_1} < x^{0.07}$). Then:
1. There exists an explicit nonempty subproduct $S \subseteq \{d, e, p\}$ **containing the prime variable $p$** whose scale $N_S := \prod_{v \in S} V$ lies in $(y_1 / 8,\; z_1]$;
2. The induced coefficient sequence $\alpha_S(n_S)$ on $n_S \sim N_S$ (supported on $P^-(n_S) \ge z_0$) satisfies the Siegel–Walfisz condition `Fixed.tex` eq. `(eq:SiegelWalfisz)`.

*Proof.*
1. *(Existence of $S \ni p$ in $(y_1 / 8, z_1]$):* Since $D < d \le 2D$, $E < e \le 2E$, $P < p \le 2P$ and $d e \le y_1 < d e p$, we have $D E < d e \le y_1$ and $8 D E P \ge d e p > y_1 \implies D E P > y_1 / 8$. Also $y_1^2 / 8 < x^{0.14} < z_1$. Inspect four exhaustive cases:
   - If $P > y_1 / 8$, take $S = \{p\}$ ($N_S = P \in (y_1 / 8, z_1]$).
   - Else $P \le y_1 / 8$. If $D P > y_1 / 8$, take $S = \{d, p\}$ ($N_S = D P \in (y_1 / 8, y_1^2 / 8] \subset (y_1 / 8, z_1]$ since $D \le D E < y_1$).
   - Else if $E P > y_1 / 8$, take $S = \{e, p\}$ ($N_S = E P \in (y_1 / 8, y_1^2 / 8] \subset (y_1 / 8, z_1]$ since $E \le D E < y_1$).
   - Else take $S = \{d, e, p\}$ ($N_S = D E P \in (y_1 / 8, y_1^2 / 8] \subset (y_1 / 8, z_1]$ since $D E < y_1$ and $P \le y_1 / 8$).
   In every case $p \in S$, $N_S \in (y_1 / 8, z_1]$, and after `lmm:Separation` + line 2314, $p \in \mathcal{I}_3$ is decoupled from the remaining variables in $S \setminus \{p\}$.
2. *(Siegel–Walfisz):* Write $n_S = r \cdot p$ where $r \sim N_S / P$ is the product of the variables in $S \setminus \{p\}$. In all four Buchstab invocations (`lmm:Buchstab`, `Fixed.tex` line 1785), $|\alpha_d|, |\beta_e| \le 1$, and since $P^-(n_S) \ge z_0 = x^{1/(\log\log x)^3}$ every $n_S$ has $\Omega(n_S) \le (\log\log x)^3$ prime factors, giving the uniform pointwise bound $|\alpha_S(n_S)| \le 3^{(\log\log x)^3} \ll x^{1/1000}$ alongside the divisor bound $|\alpha_S(n_S)| \le \tau_3(n_S)$. Fix $d_{\mathrm{SW}} \ge 1$, $q_{\mathrm{SW}} \ge 1$, $(b, q_{\mathrm{SW}}) = 1$, and $A > 1$.
   - If $(\log x)^{3A + C + 16} < q_{\mathrm{SW}} \le N_S^{1/2}$: by Shiu's Brun–Titchmarsh bound (valid uniformly for $q_{\mathrm{SW}} \le N_S^{1/2}$), $\sum_{n_S \sim N_S, n_S \equiv b (q_{\mathrm{SW}})} \tau_3(n_S) + \frac{1}{\varphi(q_{\mathrm{SW}})} \sum_{n_S \sim N_S} \tau_3(n_S) \ll \frac{N_S (\log x)^3}{q_{\mathrm{SW}}} \ll_A N_S (\log N_S)^{-A}$.
   - If $q_{\mathrm{SW}} > N_S^{1/2}$: by the pointwise bound $|\alpha_S(n_S)| \le 3^{(\log\log x)^3} \ll N_S^{1/4}$ (as $N_S > y_1 / 8 \gg x^{0.01}$),
     $$\sum_{\substack{n_S \sim N_S \\ n_S \equiv b \pmod{q_{\mathrm{SW}}}}} |\alpha_S(n_S)| + \frac{1}{\varphi(q_{\mathrm{SW}})} \sum_{n_S \sim N_S} |\alpha_S(n_S)| \ll \Bigl(\frac{N_S}{q_{\mathrm{SW}}} + 1\Bigr) N_S^{1/4} \ll N_S^{3/4} \ll_A \frac{N_S}{(\log N_S)^A}.$$
   - If $q_{\mathrm{SW}} \le (\log x)^{3A + C + 16}$: for each fixed $r \sim N_S / P$ with $(r, d_{\mathrm{SW}} q_{\mathrm{SW}}) = 1$, the condition $(r p, d_{\mathrm{SW}}) = 1$ excludes at most $\omega(d_{\mathrm{SW}}) \le \tau(d_{\mathrm{SW}})$ primes $p \in \mathcal{I}_3$. Since $\log P \ge \log z_0 = \frac{\log x}{(\log\log x)^3}$, we have $q_{\mathrm{SW}} \le (\log P)^{4A + 2C + 20}$, so the classical Siegel–Walfisz theorem on the prime interval $\mathcal{I}_3$ gives for every $B > 0$:
     $$\sum_{\substack{p \in \mathcal{I}_3 \\ p \equiv b \overline{r} \pmod{q_{\mathrm{SW}}}}} 1 - \frac{1}{\varphi(q_{\mathrm{SW}})} \sum_{\substack{p \in \mathcal{I}_3 \\ (p, q_{\mathrm{SW}}) = 1}} 1 \ll_B P \exp\!\left(-c_B \sqrt{\log P}\right) \ll_{B'} \frac{P}{(\log x)^{B'}}.$$
     Choosing $B' = A + C + 20$ and summing over $r \sim N_S / P$ (with $\sum_r |\gamma_r| \ll (N_S / P)(\log x)^3$) plus the $\le \tau(d_{\mathrm{SW}})$ excluded primes per $r$ (contributing $\ll \tau(d_{\mathrm{SW}}) (N_S / P)(\log x)^3 \ll \tau(d_{\mathrm{SW}}) N_S / z_0^{1/2}$) yields $\ll_A N_S \tau(d_{\mathrm{SW}}) (\log N_S)^{-A}$. $\square$

### Lemma 2.2 (Upgraded `VBounds` Without `lmm:SmallTypeII`'s $11/21$ Cap)
Set the Buchstab cutoff in §2 to $y_1^{\mathrm{Buch}} := 8 y_1 = 8 X^{1 - \frac{15}{8}\theta - 20\varepsilon_1}$ (note the constant factor $8 = X^{o(1)}$ is absorbed by the strict $\varepsilon_1$ margins of `Lemma 10.4` and `Prop 11.1`, while ensuring by **Lemma 2.1(1)** that the selected subproduct $S \ni p$ satisfies **$N_S \in (y_1^{\mathrm{Buch}} / 8, z_1] = (y_1, z_1]$** literally!). Let $\mathcal{Q} \subseteq \{q \sim X^\theta : (q, a) = 1\}$ be any set of moduli ($\theta \in [\frac{1}{2} - \varepsilon_1, \frac{10}{19} - \varepsilon]$) such that for every dyadic scale $N \in [y_1, z_1]$:
- if $N \ge \max(y_1, X^{2\theta - 1 + 9\varepsilon_1})$, every $q \in \mathcal{Q}$ admits a factorization $q = q_1 q_2$ satisfying (1.1)–(1.2) (`Proposition 1.1`), and
- if $y_1 \le N \le X^{2\theta - 1 + 9\varepsilon_1}$, every $q \in \mathcal{Q}$ admits a factorization $q = q_1 q_2$ satisfying `Prop 12.2` (`Fixed.tex` lines 2170–2171 with $Q_1 \leftrightarrow Q_2$ swapped, plus $N Q_1 Q_2 < X^{1-\varepsilon_1}$ and `lmm:Simplification`).
Then `Fixed.tex` `prpstn:VBounds` holds summed over $q \in \mathcal{Q}$ for all four Buchstab invocations (`Fixed.tex` lines 1926, 2040, 2052, 2064), WITHOUT invoking `lmm:SmallTypeII` or any $Q < X^{11/21}$ hypothesis!

*Proof.* Perform `Fixed.tex` lines 2304–2315 verbatim (separation via `lmm:Separation`, subdividing $\mathcal{I}_3$ into $O((\log X)^C)$ subintervals, replacing $P^-(d), P^-(n) \ge p$ by $\ge P'$ via `lmm:SmallSets` — none of which uses $Q < X^{11/21}$!). This reduces `prpstn:VBounds` on $\mathcal{Q}$ to $O((\log X)^{O(1)})$ bilinear sums $\sum_{q \in \mathcal{Q}} |\Delta(q)|$ where the short variable $n_S \sim N_S \in [y_1, z_1]$ is a subproduct of $\{d, e, p\}$ supported on $P^-(n_S) \ge z_0$ and satisfying Siegel–Walfisz by **Lemma 2.1**, and the complementary variable $m_S \sim X / N_S$ is divisor-bounded. Dissecting $(q_1, q_2)$ into $O((\log X)^2)$ dyadic ranges and bounding the non-negative sum over $q \in \mathcal{Q}$ by the full sum over $q_1 \sim Q_1, q_2 \sim Q_2$ directly applies **Proposition 1.1** (if $N_S \ge X^{2\theta - 1 + 9\varepsilon_1}$) or **Maynard I `Prop 12.2`** (`Fixed.tex` lines 2167–2181 & 3530–3560, if $N_S \le X^{2\theta - 1 + 9\varepsilon_1}$). $\square$

### Lemma 2.3 (Extension of Maynard I `lmm:KRough` and `Prop 11.1` to $1 \le M < y_1$)
In Maynard I `Fixed.tex` `prpstn:TripleDivisor` (line 1995) and `lmm:KRough` (line 5166), the hypothesis $M \ge x^\epsilon$ is unnecessary (and $Q R < x^{11/21}$ on line 1993 is unused): both hold verbatim for **ALL $1 \le M < y_1 = x^{1 - 20\varepsilon_1} / (Q R)^{15/8}$** whenever $x^{2\varepsilon_1} \le N_1 \le N_2 \le N_3 \le x^{3/7 + \varepsilon_1}$, $M N_1 N_2 N_3 \asymp x$, and $Q, R$ satisfy the two `lmm:KRough` windows of `Fixed.tex` lines 5266–5289.

*Proof.* Inspecting the complete proof chain in `Fixed.tex` verbatim:
1. `lmm:SmoothReduction` (`Fixed.tex` lines 4654–4688) assumes ONLY $N_j \ge x^\epsilon$ (never $M \ge x^\epsilon$; eq. line 4678 uses $M N \asymp x$ and $M x^{o(1)} \ll_B x (\log x)^{-B}$ since $M \le y_1 \ll x^{0.1}$).
2. `lmm:K1` (`Fixed.tex` lines 4891–4930) assumes ONLY $x^{2\epsilon} \le N_1 \le N_2 \le N_3$ and $Q \ge x^{2\epsilon}$ (valid for all $M \ge 1$).
3. `lmm:K2` (`Fixed.tex` lines 4989–5020) and `lmm:K3` (`Fixed.tex` lines 5068–5155) use ONLY $M \ge 1$ ($\sum_{m \sim M} 1 \ll M$ on lines 5117, 5135, 5141) and `(eq:N3Constraint)` + `(eq:MConstraint)` (lines 5150–5152).
4. `Proof of lmm:KRough` (lines 5183–5247) and `Proof of prpstn:TripleDivisor` (lines 5257–5295) combine `(Q R, 1)` and `(Q, R)` using ONLY $1 \le M < y_1$, `(eq:N3Range1)`, `(eq:N3Range2)`, `(eq:N3Lower)`, and `(eq:N3Upper)` (never using $M \ge x^\epsilon$ or $Q R < x^{11/21}$). $\square$

---

### Proof of Theorem M3-A1 (Smooth Moduli $\theta = \frac{10}{19} - \varepsilon$)
Fix $a \in \mathbb{Z}\setminus\{0\}$, $\varepsilon \in (0, 1/50]$, and $A > 0$. Set $\eta := \varepsilon / 100000$, and let $\varepsilon' := \varepsilon / 2 \in (0, 1/100]$, $\varepsilon_1 := \varepsilon' / 1000 = \varepsilon / 2000$, $\eta_{\mathrm{int}} := \varepsilon' / 50000 = \varepsilon / 100000 = \eta$.

1. **Dyadic Reduction, Smoothness Rescaling, and Average Prime-Power Bound**:
   - Terms with $q \le x^{1/2}(\log x)^{-B_0(A)}$ contribute $O_A(x/(\log x)^A)$ by Bombieri–Vinogradov.
   - Dissecting $n \sim y \in (x(\log x)^{-A-2}, x]$ (with $n \le x(\log x)^{-A-2}$ contributing $O_A(x/(\log x)^A)$ by Brun–Titchmarsh) and $q \sim Q \in (y^{1/2}(\log y)^{-B_0}, x^{10/19 - \varepsilon}]$, for all sufficiently large $x \ge x_0(A, \varepsilon)$ we have $\frac{\log x}{\log y} \le 1 + \min(\frac{\varepsilon}{10}, 0.01)$, hence:
     $$Q = y^\theta \quad\text{with}\quad \theta \in \Bigl[\frac{1}{2} - \varepsilon_1,\; \frac{10}{19} - \varepsilon'\Bigr], \qquad P^+(q) \le x^\eta \le y^{1.01\eta} < y^{2\eta_{\mathrm{int}}}.$$
   - Thus it suffices to prove for every dyadic scale $X := y$ and every $\theta \in [\frac{1}{2} - \varepsilon_1, \frac{10}{19} - \varepsilon']$:
     $$\sum_{\substack{q \sim X^\theta \\ P^+(q) \le X^{2\eta_{\mathrm{int}}},\; (q, a) = 1}} \left|\Delta(\mathbf{1}_{\mathbb{P}}; [X, 2X]; q, a)\right| \ll_{a, A, \varepsilon} \frac{X}{(\log X)^A}. \tag{2.1}$$
   - *Passing from $\mathbf{1}_{\mathbb{P}}$ to $\Lambda(n)$*: Partial summation transfers (2.1) to $\mathbf{1}_{\mathbb{P}}(n) \log n$. For the prime-power difference $\Lambda - \mathbf{1}_{\mathbb{P}}\log$, separating the at most one prime power with $p^k = a$ (which satisfies $p^k \equiv a \pmod q$ for every $q \le x^\theta$ coprime to $a$, contributing $\ll_a x^\theta$) from $p^k \neq a$ gives
     $$\sum_{\substack{q \le x^\theta \\ (q, a) = 1}} \left|\Delta(\Lambda - \mathbf{1}_{\mathbb{P}}\log; x; q, a)\right| \ll_a x^\theta + (\log x) \sum_{\substack{p^k \le x,\; k \ge 2 \\ p^k \neq a}} \tau(|p^k - a|) + \sum_{q \le x^\theta} \frac{x^{1/2} \log x}{\varphi(q)} \ll_a x^\theta + x^{1/2 + o(1)} \ll_{a, A} \frac{x}{(\log x)^A}.$$

2. **Pointwise Triangle Inequality & Piece-Specific Greedy Smooth Splitting**:
   Apply Maynard I's Section 7 sieve/combinatorial decomposition (`Fixed.tex` lines 942–1005) on $[X, 2X]$ with aligned Buchstab cutoff $y_1 := X^{1 - \frac{15}{8}\theta - 20\varepsilon_1}$. By the pointwise triangle inequality $|\Delta(\mathbf{1}_{\mathbb{P}}; q, a)| \le \sum_j |\Delta_j(q, a)|$, we bound each of the $O((\log X)^{O_A(1)})$ pieces $\Delta_j$ over $q \sim X^\theta, P^+(q) \le X^{2\eta_{\mathrm{int}}}, (q, a) = 1$ **independently**.
   Whenever a piece $\Delta_j$ admits a factorization interval $[a_{\mathrm{lo}}, a_{\mathrm{hi}}] \subseteq [0, \theta]$ of width **$a_{\mathrm{hi}} - a_{\mathrm{lo}} > 4\eta_{\mathrm{int}}$**, greedily multiplying prime factors ($\le X^{2\eta_{\mathrm{int}}}$) of $q$ yields a divisor $q_1 \mid q$ with $q_1 \in [X^{a_{\mathrm{lo}}}, X^{a_{\mathrm{lo}} + 2\eta_{\mathrm{int}}}] \subset [X^{a_{\mathrm{lo}}}, X^{a_{\mathrm{hi}}}]$; dissecting $(q_1, q_2 = q/q_1)$ into $O((\log X)^2)$ dyadic ranges bounds the non-negative sum over $q$ by the full dyadic sum over $(q_1, q_2)$.
   *(Note: Maynard I §1.1 line 310's remark mentioning `11/20` is inconsistent with `eq:Cons1` and `eq:Cons3`, whose product forces $Q_1 Q_2 < X^{11/21}$, and is likely a typo; upgrading `Prop 12.1` via Pascadi Prop. 3.7 genuinely removes the `11/21` barrier.)*

3. **Universal Real-Algebraic Verification (`M3FixedCert.m3_smooth_core_pieces` & `m3_smooth_vbounds_pieces`)**:
   For **ALL real $\varepsilon' \in (0, 1/50]$** and **ALL real $\theta \in [\frac{1}{2} - \varepsilon_1, \frac{10}{19} - \varepsilon']$**, `M3FixedCert.m3_smooth_core_pieces` and `m3_smooth_vbounds_pieces` verify that every exponent inequality across Maynard I §§7–20 holds with greedy smooth splitting width **$> 4\eta_{\mathrm{int}}$** (strictly exceeding $2\eta_{\mathrm{int}} > 1.01\eta$!):
   - **`Prop 7.1` (`Prop 8.2` Zhang §17 + `Lemma 8.10` BasicTypeII)**: `Lemma 8.10` holds for all moduli up to $\theta < 127/224 - 10\varepsilon_1$. In `Prop 8.2`, $a_z \in [\max(0, 2\theta - 1 + 16\varepsilon_1),\; \frac{4 - 7\theta - 20\varepsilon_1}{5}]$ has width $> 4\eta_{\mathrm{int}}$ and satisfies the exact `Prop 8.2` bounds $7 q_z + 12 r_z < 4 - 19\varepsilon_1$ and $q_z + \varepsilon_1 < N < 1 - 6\varepsilon_1 - q_z$ (`Fixed.tex` lines 1113–1114) as well as all `lmm:Zhang1`/`lmm:Zhang2` bounds.
   - **`Prop 7.3` (§9, $J = 4, 5, 6$)**: Uses only `Prop 7.1` and `Prop 8.3` (`prpstn:TripleRough`, unfactored moduli); all §9 Case 1 and Case 2 bounds hold.
   - **`Prop 7.2` & `Lemma 10.4` (§10, Type I with smooth factor)**: With aligned cutoff $y_1 = X^{1 - \frac{15}{8}\theta - 20\varepsilon_1} > X^{2\varepsilon_1}$ and correcting `Fixed.tex` line 1889's minor typo ($Q^{1/16} \to Q^{1/8}$), all `Lemma 10.4` inequalities and the $r = 1$ Fundamental Lemma hold.
   - **`Prop 7.4` / `Prop 11.1` / `Lemma 20.7` (§20, $\tau_3$)**: By **Lemma 2.3**, `lmm:KRough` holds for ALL $1 \le M < y_1$. Combining $(Q, 1)$ and $(Q/R, R)$ covers $N_3 \in [(X/M)^{1/3 - \varepsilon_1}, X^{3/7 + \varepsilon_1}]$ with exact `Fixed.tex` line 5284 margin $y_1 + \frac{5}{2}\theta - 1 + 15\varepsilon_1 < \frac{1 - y_1}{3} - \varepsilon_1$ and greedy $b = \log_X R$ width $> 4\eta_{\mathrm{int}}$.
   - **Upgraded `VBounds` (`Lemma 2.2`, $N \in [y_1, X^{1/7 + 10\varepsilon_1}]$)**: Splitting at $N_{\mathrm{split}} := \max(y_1, X^{2\theta - 1 + 9\varepsilon_1})$:
     1. *Upper sub-interval $N \in [N_{\mathrm{split}}, X^{1/7 + 10\varepsilon_1}]$*: **Proposition 1.1** (`(P1)–(P4)` with `-480 ε₁` + all five conditions (1.1)) has feasible $a = \log_X Q_1$ width $> 4\eta_{\mathrm{int}}$.
     2. *Lower sub-interval $N \in [y_1, X^{2\theta - 1 + 9\varepsilon_1}]$*: **Maynard I `Prop 12.2`** (`Fixed.tex` lines 2167–2181 & 3530–3560, $Q_1 \leftrightarrow Q_2$ swapped, plus $N Q_1 Q_2 < X^{1-\varepsilon_1}$ and `lmm:Simplification`) has feasible $a = \log_X Q_1$ width $> 4\eta_{\mathrm{int}}$.
     *(Exact boundary: $2\theta - 1 < 1 - \frac{9}{5}\theta \iff \theta < \frac{10}{19}$!)*

Combining all pieces proves (2.1) and **Theorem M3-A1**. $\square$

---

## 3. Proof of Theorem M3-A2 (Explicit Pin-Free $3$-Factor Family $\mathcal{Q}_3^{\mathrm{fix}}(x)$ & Strict Positive-Width $k = 3, 4$ Families)

### 3.1 Explicit Pin-Free $3$-Factor Family $\mathcal{Q}_3^{\mathrm{fix}}(x)$ at $\theta_0 = 0.5255 > 21/40$
Since $I_1 = [0.0062, 0.0078]$ and $I_2 = [0.0450, 0.0470]$ are disjoint closed intervals and no prime factor of $q_0$ lies in $I_1 \cup I_2$, every $q \in \mathcal{Q}_3^{\mathrm{fix}}(x)$ has a **unique** factorization $q = p_1 p_2 q_0$ with $p_1 \| q$, $p_2 \| q$, and $\gcd(q_0, p_1 p_2) = 1$.
1. **Equidistribution**: Under the dyadic bridge $n \sim y \in (x(\log x)^{-A-2}, x]$ ($\log x / \log y \le 1 + 10^{-8}$ for $x \ge x_0(A)$), every $q \in \mathcal{Q}_3^{\mathrm{fix}}(x) \cap (y^{1/2}(\log y)^{-B_0}, x^{0.5255}]$ has $\theta' = \log_y Q \in [\frac{1}{2} - 5\times 10^{-7},\; 0.5255 + 5\times 10^{-7}]$, $\beta_1(y) \in [0.0062, 0.007801]$, and $\beta_2(y) \in [0.0450, 0.04701]$. Setting $\varepsilon_{\mathrm{core}} := 5\times 10^{-4}$ and $\varepsilon_1 := 5\times 10^{-7}$, `M3FixedCert.m3_kfactor_pinfree_q3` proves $\theta' \le \frac{10}{19} - \varepsilon_{\mathrm{core}}$ — so **every non-divisor piece** (`Lemma 8.10`, `Prop 7.3`, `Lemma 10.4`, `y_1 > 2\varepsilon_1`, `Prop 11.1` lower bound, and all 5 inequalities of `Prop 8.2` once $a_z = d_Z \in [a_{z,\mathrm{lo}}, a_{z,\mathrm{hi}}]$) follows directly from `M3FixedCert.m3_smooth_core_pieces (ε := 5/10000) θ'` — AND verifies across **ALL real $(\theta', \beta_1, \beta_2)$** in this box:
   - $Q_1 = p_1 p_2$ ($d_Z = \beta_1 + \beta_2$) lies strictly inside both `Prop 8.2` (with `-20 ε₁`) and `Prop 11.1` (`Lemma 2.3`),
   - `Prop 12.2` covers $[y_1, 2\theta' - 1 + 9\varepsilon_1]$ in 2 strict-margin steps ($Q_1 = p_2$, then $Q_1 = p_1$),
   - **Proposition 1.1** (`-480 ε₁`) covers $[2\theta' - 1 + 9\varepsilon_1, 1/7 + 10\varepsilon_1]$ in 2 strict-margin steps ($Q_1 = 1$ on $[2\theta' - 1 + 9\varepsilon_1, 1/10]$ and $Q_1 = p_1 p_2$ on $[1/10, 1/7 + 10\varepsilon_1]$).
   Invoking **Lemma 2.2** and **Lemma 2.3** proves equidistribution for $\mathbf{1}_{\mathbb{P}}$ and (by the average prime-power bound of §2) for $\Lambda$.
2. **Exact Rational Asymptotic Lower Density ($> 0.60\%$)**:
   Let $P_j := \{p \text{ prime} : \log_x p \in I_j\}$ ($j = 1, 2$). For each pair $(p_1, p_2) \in P_1 \times P_2$, $Y := x^{0.5255} / (p_1 p_2) \ge x^{0.4707} \to \infty$, and by the elementary union bound
   $$\#\{q_0 \le Y : \forall\, p \mid q_0,\; p \notin P_1 \cup P_2\} \ge \lfloor Y \rfloor - \sum_{p \in P_1 \cup P_2} \left\lfloor \frac{Y}{p} \right\rfloor \ge Y \left(1 - \sum_{p \in P_1 \cup P_2} \frac{1}{p} - O(Y^{-1})\right).$$
   By unique factorization, Mertens' second theorem $\sum_{p \in P_j} \frac{1}{p} = \log(b_j / a_j) + O(1/\log x)$, and $\frac{b-a}{b} \le \log(b/a) \le \frac{b-a}{a}$ ($0 < a < b$):
   $$\liminf_{x \to \infty} \frac{|\mathcal{Q}_3^{\mathrm{fix}}(x)|}{x^{0.5255}} \ge \left(1 - \frac{0.0016}{0.0062} - \frac{0.0020}{0.0450}\right) \cdot \frac{0.0016}{0.0078} \cdot \frac{0.0020}{0.0470} = \frac{15568}{2557035} = 0.00608830\dots > \frac{6}{1000} = 0.60\%,$$
   verified in `M3FixedCert.m3_kfactor_pinfree_q3`. Since $|\mathcal{Q}_3^{\mathrm{fix}}(x) \cap [1, x^{1/2}]| \le x^{1/2} = o(x^{0.5255})$, the subset above $x^{1/2}$ carries the same $> 0.60\%$ asymptotic lower density.

### 3.2 Strict Positive-Width Achievability for $k = 3$ ($\frac{81}{154} - \varepsilon$) and $k = 4$ ($\frac{571}{1085} - \varepsilon$), and Model-Level Upper Bound
1. **Strict Positive-Width Achievability (`M3FixedCert.m3_kfactor_strict_k3`, `m3_kfactor_strict_k4_ladder` & `m3_kfactor_strict_k4_prop12_1`)**:
   - Let $k = 3$, $\varepsilon \in (0, 5\times 10^{-5}]$ (resp. $k = 4$, $\varepsilon \in (0, 5\times 10^{-6}]$), $\theta_0 := \theta_k - \varepsilon$, $\varepsilon_1 := \varepsilon / 10000$, $w := \varepsilon / 2000$, $g_0 := 10 - 19\theta_0$. Define disjoint positive-width $x$-fixed prime intervals of width $w$:
     $$I_1 := [g_0 - 100\varepsilon_1 - 2 w,\; g_0 - 100\varepsilon_1 - w], \qquad I_2 := [7 g_0 - 800\varepsilon_1 - 2 w,\; 7 g_0 - 800\varepsilon_1 - w],$$
     and (for $k = 4$) $I_3 := [49 g_0 - 6000\varepsilon_1 - 2 w,\; 49 g_0 - 6000\varepsilon_1 - w]$, and let $\mathcal{Q}_k^{\mathrm{fix}}(x; \varepsilon)$ be all $q = p_1 \cdots p_{k-1} q_0 \le x^{\theta_0}$ with $\log_x p_j \in I_j$ and no prime divisor of $q_0$ in $\bigcup_{j=1}^{k-1} I_j$.
   - Under dyadic rescaling $n \sim y \in (x(\log x)^{-A-2}, x]$, for $x \ge x_0(A, \varepsilon)$ large enough that $\epsilon_y := \frac{\log x}{\log y} - 1 \le \min(w, \varepsilon_1)$, every $q \in \mathcal{Q}_k^{\mathrm{fix}}(x; \varepsilon) \cap (y^{1/2}(\log y)^{-B_0}, x^{\theta_0}]$ satisfies $\theta' = \log_y Q \in [\frac{1}{2} - \varepsilon_1, \theta_0 + \varepsilon_1]$ and $\beta_j(y) = (1 + \epsilon_y)\beta_j(x) \in [\mathrm{lo}_j, \mathrm{hi}_j + w]$ (since $\mathrm{hi}_j < 1 \implies \epsilon_y \mathrm{hi}_j \le w$), matching the exact certified intervals $[g_0 - 100\varepsilon_1 - 2w, g_0 - 100\varepsilon_1]$, $[7 g_0 - 800\varepsilon_1 - 2w, 7 g_0 - 800\varepsilon_1]$, and $[49 g_0 - 6000\varepsilon_1 - 2w, 49 g_0 - 6000\varepsilon_1]$ in `M3FixedCert.m3_kfactor_strict_k3`, `m3_kfactor_strict_k4_ladder`, and `m3_kfactor_strict_k4_prop12_1`!
   - Those Lean theorems verify **strict `<` inequalities** across **ALL real $\varepsilon$**, **ALL real $\theta' \in [\frac{1}{2} - \varepsilon_1, \theta_0 + \varepsilon_1]$**, and **ALL real $(\beta_1, \dots, \beta_{k-1})$** in these boxes for:
     - Direct embedding into `m3_smooth_core_pieces (ε := ε / 10) θ'`,
     - Disjoint positive intervals $0 < \beta_1 < \beta_2 (< \beta_3)$ (giving unique factorization and strictly positive asymptotic lower density via Mertens + union bound, since $\sum (w / \text{lo}_j) \le 3 w / (g_0 / 2) \ll \varepsilon \ll 1/2$!),
     - Zhang `Prop 8.2` (strict `<` with `-20 ε₁`) and `Prop 11.1` (`Lemma 2.3`) at $d_Z = \sum_{j=1}^{k-1} \beta_j$,
     - Strict `Prop 12.2` ladder ($k = 3$: $\beta_2 \to \beta_1$; $k = 4$: $\beta_3 \to \beta_1 + \beta_2 \to \beta_2 \to \beta_1$) covering $[y_1, 2\theta' - 1 + 9\varepsilon_1]$,
     - Strict **Proposition 1.1** (`-480 ε₁`) with $a = 0$ on $[2\theta' - 1 + 9\varepsilon_1, 1/10]$ and $a = d_Z$ on $[1/10, 1/7 + 10\varepsilon_1]$.
   This proves strict positive-width achievability for both $k = 3$ ($\frac{81}{154} - \varepsilon$) and $k = 4$ ($\frac{571}{1085} - \varepsilon$).
2. **Model-Level Upper Bound (when $P^-(q_0) > x^{(4-7\theta)/5}$)**:
   Suppose $q = p_1 \cdots p_{k-1} q_0 \sim X^\theta$ ($\theta \ge 1/2$) has $r = k - 1$ small prime factors $s_1 \le \dots \le s_r$ and $P^-(q_0) > X^{(4-7\theta)/5}$ (for example, whenever $k \in \{2, 3, 4\}$ and $q$ is a product of $k$ primes $p_1 \le \dots \le p_{k-1} \le q_0$, since then $q_0 \ge q^{1/k} \ge X^{1/8} = X^{0.125} > X^{0.10} \ge X^{(4-7\theta)/5}$!). Set $g := 10 - 19\theta > 0$. In `Prop 12.2`, any divisor $d = X^s$ covers $N \in (2\theta - 1 - s, \frac{4 - 7\theta - s}{6})$; working backward from $N = 2\theta - 1$, covering up to $2\theta - 1 - S$ without gaps forces the next subset sum $d$ to satisfy $\frac{4 - 7\theta - d}{6} \ge 2\theta - 1 - S \iff d \le g + 6 S$. By induction from $S_0 = 0$, the maximal subset sum reachable without gaps satisfies $S_j \le S_{j-1} + (g + 6 S_{j-1}) = 7 S_{j-1} + g$, hence $S_r \le \frac{7^r - 1}{6} g$. Since $P^-(q_0) > X^{(4-7\theta)/5}$, the divisor required by Zhang `Prop 8.2` in $(2\theta - 1, \frac{4-7\theta}{5})$ must be a subset product of $\{p_1, \dots, p_r\}$, forcing $S_r \ge 2\theta - 1 \iff \frac{7^{k-1} - 1}{6}(10 - 19\theta) \ge 2\theta - 1 \iff \theta \le \frac{10 S_{k-1} + 1}{19 S_{k-1} + 2} = \theta_k$. $\square$

---

## 4. Honest Remaining Distance to Full `GOAL.md` (Classical $\mathrm{EH}(\theta < 1)$ for All/Prime Moduli)

Theorems M3-A1 and M3-A2 establish a genuine unconditional advance for fixed-$a$ full-prime $|\Delta|$ beyond both Maynard I (`11/21`) and Stadlmann (`21/40`, noting Stadlmann's uniformity in $a$), while exposing with sharp precision the two remaining cliffs separating this track from full `GOAL.md`:
1. **Why Smooth Fixed-$a$ $|\Delta|$ Stops at $\frac{10}{19}$ Here**: Upgrading `Prop 12.1` via Pascadi Prop. 3.7 completely cleared the `11/21` spectral wall, exposing `Prop 12.2` (`Fixed.tex` §16, pure Weil bound) vs. `Prop 8.2` (`Fixed.tex` §17, Zhang) at $2\theta - 1 < 1 - \frac{9}{5}\theta \iff \theta < \frac{10}{19}$. Pushing smooth fixed-$a$ $|\Delta|$ further toward Maynard I's §17 ceiling $\frac{9}{17} = 0.52941$ requires improving `Prop 12.2` itself (e.g., twisted multiplicativity / bilinear Kloosterman cancellation on the §16 sum, a clean Milestone M4 target).
2. **Prime Moduli $q = p$ (`B008`) & $\theta \to 1$**: Both **Proposition 1.1** ($Q_1 < N$) and `Prop 12.2` ($Q_1 Q_2^2 < x N$) require a nontrivial modulus factorization $q = q_1 q_2$ when $N < x^{1/7}$ and $\theta > 1/2$. For unfactored prime moduli $q = p$, `Lemma 8.10`, `Prop 8.3`, and `Prop 11.1` ($Q_2 = 1$) leave an irreducible **balanced 4-factor wall** $n = n_1 n_2 n_3 n_4$ ($n_i \approx x^{1/4}$, `B008`) where no factorization into two factors near $x^{1/2}$ avoids the Type II barrier at $\theta = 1/2$. Breaking prime moduli for full $\mathbf{1}_{\mathbb{P}}/\Lambda$ remains completely open and is our primary target for Milestone M4.
