# Explainer: Primes in Arithmetic Progressions to Large Moduli (`v1.0.0`)

*A plain-language guided tour for curious readers, non-specialists, and mathematicians scanning the repository. The formal manuscript ([`paper/primes_ap_large_moduli.tex`](paper/primes_ap_large_moduli.tex)) is the authoritative source; if anything in this informal guide seems to disagree with it, the manuscript governs.*

---

## 1. The big question: How fairly do primes land in remainder buckets?

Take a large cutoff $x$ (say $x = 10^{100}$) and pick a divisor $q$ (called the *modulus*). When we divide every prime number $p \le x$ by $q$, the remainder $a = p \bmod q$ must be coprime to $q$ (except for the tiny number of primes dividing $q$). There are $\varphi(q)$ such allowed remainder buckets.

Dirichlet proved in 1837 that every allowed bucket gets infinitely many primes, and the Prime Number Theorem for Arithmetic Progressions says that for any *fixed* $q$, the primes split almost equally across all $\varphi(q)$ buckets as $x \to \infty$.

The real mystery starts when $q$ **grows as a power of $x$**, say $q \le x^\theta$:
- If $\theta$ is small, each bucket still holds plenty of primes, and we expect the discrepancy
  $$\Delta(\Lambda; x; q, a) := \sum_{\substack{n \le x \\ n \equiv a \pmod q}} \Lambda(n) - \frac{1}{\varphi(q)}\sum_{\substack{n \le x \\ (n, q) = 1}} \Lambda(n)$$
  to be tiny compared to the total size $x$.
- In 1965, **Bombieri and Vinogradov** proved that on average over all moduli $q \le x^{1/2}(\log x)^{-B}$, even if an adversary picks the *worst* remainder $a(q)$ for every $q$, the total error is tiny: $O_A(x/(\log x)^A)$.
- Surprisingly, even assuming the **Generalized Riemann Hypothesis (GRH)**—one of the hardest unsolved problems in mathematics—gets stuck at the exact same square-root barrier $\theta = 1/2$!
- The **Elliott–Halberstam conjecture** predicts that this average equidistribution actually holds for every $\theta < 1$, all the way past $1/2$ to $1$.

> **Honest boundary upfront:** This paper does **not** prove the full Elliott–Halberstam conjecture. In particular, it does **not** break $\theta = 1/2$ for *prime* moduli $q = p$, nor does it approach $\theta \to 1$. What it does is break past $\theta = 1/2$ unconditionally on two structured modulus fronts where $q$ has nontrivial factors, with full primes, full absolute values $|\Delta|$, and arbitrary polylogarithmic error $O_A(x/(\log x)^A)$.

---

## 2. Two flavors of the problem: Fixed lane vs. Worst-case lane

Breaking $\theta = 1/2$ splits naturally into two very different games:

1. **Fixed residue class $a$ (Part I):** Imagine fixing a single remainder, such as $a = 1$ (primes of the form $k q + 1$), and summing $|\Delta(x; q, 1)|$ over moduli $q \le x^\theta$.
   - Maynard I (2025) reached $\theta = 11/21 \approx 0.52381$ for moduli with a convenient factor.
   - Stadlmann (2025) reached $\theta = 21/40 = 0.52500$ for squarefree smooth moduli (with implied constants uniform in $a$).
   - **What Part I achieves:** By upgrading Maynard I's Section 15 spectral large sieve with Alexandru Pascadi's 2025 Kim–Sarnak ($\theta_{\max} \le 7/32$) estimate (`arXiv:2505.00653v2`, the one unrefereed preprint used in this work) and aligning the Buchstab cutoff ($y_1^{\mathrm{Buch}} = 8 y_1$) to remove the hidden $11/21$ barrier on small Type II sums, we reach:
     - **$\theta = \frac{10}{19} - \varepsilon$** ($\frac{10}{19} \approx 0.52632$) on $x^{\varepsilon/10^5}$-smooth moduli;
     - **Zero smoothness at all** on explicit $3$-factor moduli $q = p_1 p_2 q_0$ (arbitrary $q_0$!), beating $21/40$ at $\theta_0 = 0.5255$ with **asymptotic lower density $> 0.60\%$** among all integers $\le x^{0.5255}$, and reaching $\frac{81}{154} - \varepsilon \approx 0.52597$ ($3$-factor) and $\frac{571}{1085} - \varepsilon \approx 0.52627$ ($4$-factor).
   - *Important caveat:* Because Part I inherits Kuznetsov spectral bounds, its implied constants depend on the fixed shift $a$ (unlike Stadlmann's pure Deligne/$q$-vdC bounds), so it does not directly tighten bounded prime gaps $H_m$.

2. **Uniform residue class $\sup_{(a,q)=1}$ inside the $q$-sum (Part II):** Now an adversary gets to inspect each modulus $q$ separately and pick whichever remainder $a(q)$ maximizes the error $|\Delta(x; q, a(q))|$. This is drastically harder—Kuznetsov/automorphic averages over $q$ break down because $a(q)$ varies arbitrarily with $q$!
   - Maynard III (2025) broke $1/2$ for uniform $a$ on Type II sums down to length $N \ge x^{3/8 + O(\delta)}$, and deduced a *weak* prime equidistribution bound $O(\delta \pi(x))$ up to $x^{1/2 + 10^{-3}}$ (rather than $O_A(x/(\log x)^A)$).
   - **What Part II achieves (using published references only):**
     - **Breaking the $1/3$ Type II wall down to $1/4^+$ (Theorem 1.4):** Standard iterated Cauchy–Schwarz + Weil bounds hit an algebraic wall at length $N = x^{1/3}$. By splitting the common modulus $q = q_a q_b$ and applying Cauchy–Schwarz in the $u_a \pmod{q_a}$ variable *before* Poisson summation—so the $q_a$-phase cancels into a Ramanujan sum while the $(m, j_2)$ difference variables map bijectively with zero $+1$ spike—we lower the $4$-factor uniform-in-$a$ Type II floor all the way down to **$N \ge x^{1/4 + 33.5\delta + O(\varepsilon)}$**.
     - **Zero-Type-III Heath–Brown collapse:** Because the Type II window $[0.295, 0.4968]$ has width $> 1/5$, Heath–Brown's $K = 5$ identity leaves *no* Type III terms at all—every surviving prime configuration collapses to just two narrow bands near $\nu \approx 1/2$ (`High`) and $\nu \approx 1/4$ (`Quarter`).
     - **Two-Phase 2D Kernel-Vector Engine (Proposition 5.1):** To kill those remaining bands (and zero-smoothness $5$-factor boxes), we work directly on the 2D congruence lattice $\Lambda_D = \{(n, n') : n' \equiv b n \pmod D\}$ using shortest vectors of kernel sublattices $\Gamma_j$, doubling both $A$-bin and $B$-bin capacities. A crucial subtlety caught during automated review is that differencing cancels reciprocal phases $e(a\bar{n}/p)$ while *leaving coprimality indicators $\mathbf{1}_{p \nmid n}$ intact*; we resolve this cleanly via exact inclusion-exclusion and uniform shifted 1D Poisson summation with zero exponent loss.
     - **Headline uniform-in-$a$ theorems with full $O_A(x/(\log x)^A)$ error:**
       - **$x^{6\times 10^{-5}}$-smooth moduli:** $\theta = \mathbf{\frac{1}{2} + 10^{-3} = 0.501}$ (Theorem 1.6);
       - **Pin-free zero-smoothness $5$-factor moduli** ($q = p_1 p_2 p_3 p_4 q_0$, arbitrary $q_0$): $\delta_0 = 5\times 10^{-5}$ (lower density $> 6.28\times 10^{-11}$) and $\delta_0 = 2\times 10^{-4}$ (lower density $> 1.02\times 10^{-13}$), plus pure $5$-prime and balanced $m = 3$ $\tau_4$ corollaries (Theorem 1.7).

---

## 3. Frequently Asked Questions

**Q1. Are you a professional number theorist?**  
No. I am a psychiatry researcher working on analytic number theory as an amateur, collaborating interactively with AI tools (Google Gemini / Antigravity, with independent read-only adversarial audits by OpenAI Codex and Anthropic Claude) and using Lean 4 and exact rational Python code to keep the algebra honest.

**Q2. Did you prove the full Elliott–Halberstam conjecture?**  
**No.** Two major cliffs remain:
1. **Prime moduli $q = p$:** Every result here requires $q$ to split into multiple factors. For unfactored prime moduli, a balanced $4$-factor $(1/4)^4$ wall (fixed $a$) and quadratic-character $\chi_{p_0}$ saturation (uniform $a$) remain open.
2. **All $\theta < 1$:** Pushing fixed-$a$ past $10/19$ and uniform-$a$ well past $0.501$ requires genuinely new spectral or bilinear Kloosterman ideas beyond current dispersion ceilings.

**Q3. Does Lean 4 prove the whole paper?**  
**No.** Lean 4 (`lean/PrimesLargeModuli/`, 16 theorems, zero `sorry`, standard axioms only) checks the *real-algebraic and rational exponent inequalities, $8\mathrm{D}/7\mathrm{D}$ GCD polytope ratios, divisor ladders, Heath–Brown classifications, Two-Phase 2D continuum bounds, and the rational inequalities underlying the asymptotic lower density / PNT coefficient bounds* (not the analytic Mertens or Prime Number Theorems themselves). The analytic arguments (both the new reductions proved inline and the external theorems invoked from Maynard I/III, Bombieri–Weil, Shiu, Heath–Brown, and—in Part I only—Pascadi) are written out in LaTeX and have **not** yet been peer-reviewed by human analytic number theorists.

**Q4. Why release this publicly if it hasn't been human-refereed yet?**  
Because open science works best when intermediate results, exact scripts, Lean certificates, and honest limitations are laid bare for anyone to check, refute, or build upon. If you spot any error or gap, please open a GitHub Issue!

---

## 4. 한국어 요약 (Korean Summary)

### 이 연구는 무엇을 다루는가?
이 저장소는 해석적 정수론의 대표적 난제인 **Elliott–Halberstam 추측**("소수가 $q \le x^\theta$인 등차수열의 각 나머지 칸에 $\theta < 1$ 전체에 걸쳐 평균적으로 고르게 분포한다")을 향해, 고전적인 **Bombieri–Vinogradov 장벽($\theta = 1/2$)**을 무조건적으로 돌파하는 두 트랙의 연구 프리프린트, Lean 4 형식 인증서, 그리고 순수 유리수(`fractions.Fraction`) 검증 코드를 공개한 작업입니다.

> **저자 투명성 안내:** 저자(명우재)는 해석적 정수론 전공자가 아닌 정신건강의학과 연구자로서, 아마추어 연구자의 입장에서 AI 도구(Google Gemini / Antigravity 주도, OpenAI Codex 및 Anthropic Claude의 읽기 전용 적대적 교차 검증)와 Lean 4·정확 유리수 인증기를 결합해 본 연구를 수행했습니다. 아직 인간 정수론 전문가의 정식 동료심사(peer review)를 거치지 않았으며, 오류 제보와 수학적 비평을 언제든 환영합니다.

### 무엇을 증명했고, 무엇은 아직 증명하지 못했는가?
- **Part I (고정 나머지 $a \neq 0$, 전체 소수 $\mathbf{1}_{\mathbb{P}}/\Lambda$, 절댓값 $|\Delta|$, 오차 $O_{a,A,\varepsilon}(x/(\log x)^A)$):**
  - Maynard I(2025) §15의 스펙트럼 대형체 부분을 Pascadi(2025, `arXiv:2505.00653v2` — 본 논문에서 유일하게 참조하는 미심사 프리프린트)의 Kim–Sarnak($7/32$) 추정으로 교체하고 Buchstab 컷오프를 정렬($y_1^{\mathrm{Buch}} = 8 y_1$)해, 매끄러운 법($P^+(q) \le x^{\varepsilon/10^5}$)에서 **$\theta = \frac{10}{19} - \varepsilon$** ($\frac{10}{19} \approx 0.52632$)을 달성했습니다(Maynard I `11/21` 및 Stadlmann `21/40` 상회; 단 Stadlmann은 상수가 $a$에 균일하며 본 결과는 고정 $a$에 의존합니다).
  - 매끄러움 조건을 완전히 없앤 $3$-인수 법($q = p_1 p_2 q_0$, $q_0$ 임의)에서 $\theta_0 = 0.5255 > 21/40$에 **점근 하한 밀도(asymptotic lower density) $> 0.60\%$**를 달성했고, $k = 3$에서 $\frac{81}{154} - \varepsilon$, $k = 4$에서 $\frac{571}{1085} - \varepsilon$을 보였습니다.
- **Part II (모든 법마다 최악의 나머지 $\sup_{(a,q)=1}$를 고르는 균일 버전 — 출판 논문만 참조):**
  - 사전-Poisson $u_a \pmod{q_a}$ Cauchy–Schwarz 기법으로 $4$-인수 균일-$a$ Type II 하한을 Maynard III의 $3/8$ 및 $1/3$ 장벽 아래인 **$L = \frac{1}{4} + 33.5\delta + O(\varepsilon)$**까지 낮추었습니다(정리 1.4).
  - 2단계 커널-벡터 2D Weyl–van der Corput 엔진과 잔존 서로소 지시함수의 정확 포함-배제 + 균일 shifted 1D Poisson 합산을 결합해 bin 용량을 2배로 확장했습니다(명제 5.1).
  - 이를 통해 $x^{6\times 10^{-5}}$-매끄러운 법에서 임의의 다항로그 오차 $O_A(x/(\log x)^A)$를 갖는 **$\mathrm{EH}(\frac{1}{2} + 10^{-3})$** ($\theta = 0.501$, 정리 1.6)을 증명했고, 매끄러움과 선형 핀을 모두 제거한 $5$-인수 법($q = p_1 p_2 p_3 p_4 q_0$, $q_0$ 임의)에서도 양의 점근 하한 밀도($> 6.28\times 10^{-11}$ at $\delta_0 = 5\times 10^{-5}$, $> 1.02\times 10^{-13}$ at $\delta_0 = 2\times 10^{-4}$, 정리 1.7)를 증명했습니다.
- **아직 풀리지 않은 본질적 한계:** **완전한 고전 Elliott–Halberstam 추측은 아직 증명되지 않았습니다.** 특히 인수분해가 불가능한 **소수 법 $q = p$**에서는 고정-$a$ 균형 4-인수 $(1/4)^4$ 장벽과 균일-$a$ 이차지표 $\chi_{p_0}$ 포화 장벽이 그대로 남아 있으며, $\theta \to 1$로의 일반화도 열려 있습니다.
- **검증 범위의 정직한 경계:** Lean 4(`lean/PrimesLargeModuli/`, 16개 정리, `sorry` 0건, 표준 공리만 사용)와 순수 유리수 Python 코드(`code/verify_m3_exact_rational.py`, 부동소수점 0)는 실수·유리수 지수 부등식, 8차원/7차원 GCD 폴리토프 비율, Heath–Brown 분류 및 점근 하한 밀도의 기저 유리수 부등식을 기계 검증하며, 해석적 Fourier·Poisson·Bombieri–Weil·Kuznetsov 단계(본문 직접 증명 및 외부 인용 정리 적용 포함)는 논문 본문에서 다룹니다.
