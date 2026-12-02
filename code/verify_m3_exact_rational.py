#!/usr/bin/env python3
"""
Exact Rational Continuum Certificate (`fractions.Fraction` + `collections.Counter` ONLY!)
for Milestone M3 Track 2 (`PROOF_M3_UNIFORM_2D_QA.md` — Pin-Free 5-Factor `m = 5` Families A & B,
and Pure 3-Prime `m = 3` Uniform-in-a `tau_4(n)` Theorem).

STRICT ZERO-FLOAT POLICY:
- ALL box boundaries, dyadic rescaling pads (`eps_y = 10^-8`), `c_req`, `c_margin`,
  Phase-1 kernel-vector capacities, adversarial pullout budgets `cap_u[j]`,
  continuous sub-interval decompositions of the composite remaining cofactor `q_0'`,
  Phase-2 `A^{s2} B` bin capacities, AND exact multiset conservation (`collections.Counter`)
  are computed and asserted in 100% exact `fractions.Fraction` arithmetic (ZERO tolerance!).
- `float` is used SOLELY for human-readable terminal print formatting.

CERTIFIES CONTINUUM-WIDE (ZERO GRID SAMPLING):
1. Family A (Pin-Free Zero-Smoothness `m = 5`, `delta_0 = 5 * 10^-5`, `100x` Rung 2):
   `I_1 = [0.0234, 0.0236]`, `I_2 = [0.0819, 0.0821]`, `I_3 = [0.1029, 0.1031]`, `I_4 = [0.1253, 0.1255]`
   - ALL boxes `{6A, 4A, 5A, 4B}` via Two-Phase `BR02` across ALL `2^4 = 16` pullout subsets
     and ALL real remaining composite cofactors `q_0' in [q0'_min, q0'_max]` (partitioned into exact
     contiguous closed rational sub-intervals covering 100% of the continuum!).
   - (`4C` at `nu = b_1 ~ 1/2` is already certified symbolically in `M3UniformCert.lean`!)
   - Exact rational asymptotic lower density `> 6.28 * 10^-11` (`80,500x` Rung 2!) and pure 5-prime PNT coeff.
2. Family B (Pin-Free Zero-Smoothness `m = 5`, `delta_0 = 2 * 10^-4`, `400x` Rung 2):
   `I_1 = [0.02348, 0.02352]`, `I_2 = [0.08248, 0.08252]`, `I_3 = [0.10298, 0.10302]`, `I_4 = [0.12488, 0.12492]`
   - ALL boxes `{6A, 4A, 5A, 4B}` certified identically across 100% of the continuum!
   - Exact rational asymptotic lower density `> 1.02 * 10^-13` (`131x` Rung 2!).
3. Bonus Corollary (`m = 3` Pin-Free 3-Factor Uniform-in-a `EH(1/2 + 1.5 * 10^-3)` for Balanced 4-Fold
   Convolution `tau_4` with `n_1 in [x^{0.2499}, x^{0.2505}]`):
   `I_1 = [0.1240, 0.1245]`, `I_2 = [0.1280, 0.1285]`, arbitrary `q_0` avoiding `I_1 U I_2` (`q_0 ~ 0.249`).
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
import itertools
import time


F = Fraction


def verify_phase2_exact_interval(
    rem_disc_specs: list[tuple[str, Fraction, Fraction]],
    q0_lo: Fraction,
    q0_hi: Fraction,
    nu_lo: Fraction,
    s1: int,
    c_target: Fraction,
    max_s2: int = 4,
) -> tuple[bool, int, list[list[str]] | None]:
    """
    Exact `fractions.Fraction` check whether the indivisible remaining atoms:
      - discrete prime atoms `rem_disc_specs = [(name, lo_i, hi_i), ...]`, PLUS
      - optional composite cofactor `q0'` in `[q0_lo, q0_hi]` (included if `q0_hi > 0`)
    admit ONE fixed partition into `s2` A-bins (`0 <= s2 <= max_s2`) and 1 B-bin such that:
      - Every A-bin `i` (`1 <= i <= s2`) uses UPPER bounds `hi` and satisfies
          `sum_hi(A_i) <= nu_lo - 2^{s1 + i} * c_target`
      - The B-bin satisfies BOTH:
          `sum_lo(B) >= 2^{s1 + s2 + 1} * c_target`  AND
          `sum_hi(B) <= 2 * nu_lo - 2^{s1 + s2 + 1} * c_target`
      - Exact multiset conservation verified via `collections.Counter`!
    """
    atoms = list(rem_disc_specs)
    if q0_hi > F(0):
        atoms.append(("q0'", q0_lo, q0_hi))
    m = len(atoms)
    if m == 0:
        return False, -1, None
    expected_counter = Counter(name for name, _, _ in atoms)

    # Try s2 = 0 (all atoms in B-bin)
    L0 = F(1 << (s1 + 1)) * c_target
    U0 = F(2) * nu_lo - L0
    tot_lo = sum((lo for _, lo, _ in atoms), F(0))
    tot_hi = sum((hi for _, _, hi in atoms), F(0))
    if L0 <= tot_lo and tot_hi <= U0:
        names = [name for name, _, _ in atoms]
        assert Counter(names) == expected_counter
        return True, 0, [names]

    # Try s2 = 1 .. min(max_s2, m - 1) using exact set partitions
    def set_partitions(idxs: list[int], max_blocks: int):
        if not idxs:
            yield []
            return
        first = idxs[0]
        for rest in set_partitions(idxs[1:], max_blocks):
            for i in range(len(rest)):
                yield rest[:i] + [[first] + rest[i]] + rest[i + 1 :]
            if len(rest) < max_blocks:
                yield [[first]] + rest

    # Sort atoms by hi descending for pruning speed
    idxs = list(range(m))
    for part in set_partitions(idxs, min(max_s2 + 1, m)):
        nb = len(part)
        if nb < 2:
            continue
        s2 = nb - 1
        k_tot = s1 + s2
        if k_tot > 9:
            continue
        L_last = F(1 << (k_tot + 1)) * c_target
        U_last = F(2) * nu_lo - L_last
        if L_last > U_last:
            continue
        caps_A = [nu_lo - F(1 << (s1 + i + 1)) * c_target for i in range(s2)]
        if any(c < F(0) for c in caps_A):
            continue
        block_lo = [sum((atoms[j][1] for j in grp), F(0)) for grp in part]
        block_hi = [sum((atoms[j][2] for j in grp), F(0)) for grp in part]

        for b_idx in range(nb):
            if not (L_last <= block_lo[b_idx] and block_hi[b_idx] <= U_last):
                continue
            a_indices = [i for i in range(nb) if i != b_idx]
            # Sort A-blocks descending by hi: put largest A-block in earliest A-bin (largest cap)!
            a_indices.sort(key=lambda i: block_hi[i], reverse=True)
            if all(block_hi[a_indices[i]] <= caps_A[i] for i in range(s2)):
                bins_names = [[atoms[j][0] for j in part[a_indices[i]]] for i in range(s2)]
                bins_names.append([atoms[j][0] for j in part[b_idx]])
                flat = [nm for grp in bins_names for nm in grp]
                assert Counter(flat) == expected_counter
                return True, s2, bins_names
    return False, -1, None


def certify_q0_continuum(
    rem_disc_specs: list[tuple[str, Fraction, Fraction]],
    q0_min: Fraction,
    q0_max: Fraction,
    nu_lo: Fraction,
    s1: int,
    c_target: Fraction,
    depth: int = 0,
    max_depth: int = 10,
) -> tuple[bool, int]:
    """
    Recursively bisect `[q0_min, q0_max]` into exact contiguous closed rational sub-intervals
    until EVERY sub-interval passes `verify_phase2_exact_interval` with a single fixed partition!
    Guarantees 100% continuum coverage of ALL real `q0' in [q0_min, q0_max]` with ZERO gaps!
    """
    ok, _, _ = verify_phase2_exact_interval(rem_disc_specs, q0_min, q0_max, nu_lo, s1, c_target)
    if ok:
        return True, 1
    if depth >= max_depth or q0_max <= q0_min:
        return False, 0
    mid = (q0_min + q0_max) / F(2)
    ok_l, cnt_l = certify_q0_continuum(rem_disc_specs, q0_min, mid, nu_lo, s1, c_target, depth + 1, max_depth)
    if not ok_l:
        return False, 0
    ok_r, cnt_r = certify_q0_continuum(rem_disc_specs, mid, q0_max, nu_lo, s1, c_target, depth + 1, max_depth)
    if not ok_r:
        return False, 0
    return True, cnt_l + cnt_r


def certify_br02_box_exact(
    box_name: str,
    nu_lo: Fraction,
    nu_hi: Fraction,
    delta_lo: Fraction,
    delta_hi: Fraction,
    b_lo: list[Fraction],
    b_hi: list[Fraction],
    q1_idx: list[int],
    q2_idx: list[int],
    phase1_groups: list[list[int]],
    q0_lo: Fraction,
    q0_hi: Fraction,
    eps0: Fraction = F(1, 10**6),
    c_margin: Fraction = F(1, 10**5),
    qbh_pad: Fraction = F(1, 10**6),
    pull_pad: Fraction = F(1, 10**6),
) -> dict:
    """
    100% EXACT RATIONAL CONTINUUM certification of a single Prop. 2.1 box under Two-Phase `BR02`:
      - `q_1 = prod_{i in q1_idx} p_i` (`g = 1` ONLY via (F2)!)
      - `q_2 = q_0 * prod_{i in q2_idx} p_i`
      - `phase1_groups` is an explicit partition of `q1_idx` into `s1` Phase-1 bins `d_1', ..., d_{s1}'`!
    """
    # Verify exact partition of q1_idx
    flat_p1 = [i for grp in phase1_groups for i in grp]
    assert Counter(flat_p1) == Counter(q1_idx), "Phase 1 groups do not partition q1_idx!"
    assert set(q1_idx).isdisjoint(set(q2_idx))
    assert set(q1_idx) | set(q2_idx) == set(range(len(b_lo)))

    # Exact bounds on D = log_y q_2 = 1/2 + delta' - sum_{i in q1_idx} beta_i
    D_lo = max(q0_lo + sum((b_lo[i] for i in q2_idx), F(0)), F(1, 2) + delta_lo - sum((b_hi[i] for i in q1_idx), F(0)))
    D_hi = min(q0_hi + sum((b_hi[i] for i in q2_idx), F(0)), F(1, 2) + delta_hi - sum((b_lo[i] for i in q1_idx), F(0)))

    gamma_min = nu_lo - D_hi
    gamma_max = nu_hi - D_lo
    assert gamma_min > F(1, 10**6), f"{box_name}: gamma_min={float(gamma_min)} <= 1e-6!"

    c_req = F(2) * delta_hi + gamma_max + eps0
    c_target = c_req + c_margin
    qbh = c_req + qbh_pad

    # (F2) large-g check: P^-(q1) >= min_{i in q1_idx} b_lo[i]
    c_g1 = min(b_lo[i] for i in q1_idx)
    assert F(2) * c_g1 > c_target, f"{box_name}: F2 (2*c_g1) failed!"
    assert c_g1 > F(2) * delta_hi + eps0 + c_margin, f"{box_name}: F2 (c_g1) failed!"
    # Also ensure qbh < min(b_lo) so tilde_d1 = q_bad * h_n* can ONLY divide q0, NEVER any discrete prime p_i!
    assert qbh < min(b_lo), f"{box_name}: qbh={float(qbh)} >= min(b_lo)={float(min(b_lo))}!"

    # Phase 1 exact checks
    s1 = len(phase1_groups)
    d_p1_max = [sum((b_hi[i] for i in grp), F(0)) for grp in phase1_groups]
    d_p1_max[0] += qbh
    for j in range(s1):
        # Guarantee u_j != 0 and v_j != 0 (d_j < D_lo - 1e-4)
        assert d_p1_max[j] < D_lo - F(1, 10**4), f"{box_name}: Phase 1 bin {j} >= D_lo - 1e-4!"
        # Phase 1 diagonal saving 2^{-(j+2)} * (2*nu_lo - D_hi - d_j) >= c_target
        sav_j = (F(2) * nu_lo - D_hi - d_p1_max[j]) / F(1 << (j + 2))
        assert sav_j >= c_target, f"{box_name}: Phase 1 saving step {j} = {float(sav_j)} < {float(c_target)}!"

    # Max accidental pullout capacities per step j: cap_u[j] = 1/2 * (D_hi + d_p1_max[j]) + pull_pad
    cap_u = [(D_hi + d_p1_max[j]) / F(2) + pull_pad for j in range(s1)]

    # Enumerate ALL 2^n subsets U_pull of discrete primes {p_1, ..., p_n}
    n_disc = len(b_lo)
    disc_specs = [(f"p{i+1}", b_lo[i], b_hi[i]) for i in range(n_disc)]
    reachable_subsets = 0
    total_subintervals = 0

    for mask in range(1 << n_disc):
        pulled_idxs = [i for i in range(n_disc) if (mask >> i) & 1]
        # Can `pulled_idxs` (using their MINIMUM sizes b_lo[i] to be 100% conservative!) fit into cap_u[0..s1-1]?
        # Compute maximum leftover pullout capacity for q0 across all valid assignments!
        best_rem_cap: Fraction | None = None
        pulled_lo = [b_lo[i] for i in pulled_idxs]

        def bt(k: int, rem: list[Fraction]):
            nonlocal best_rem_cap
            if k == len(pulled_lo):
                tot_r = sum(rem, F(0))
                if best_rem_cap is None or tot_r > best_rem_cap:
                    best_rem_cap = tot_r
                return
            w = pulled_lo[k]
            for bi in range(s1):
                if rem[bi] >= w:
                    rem[bi] -= w
                    bt(k + 1, rem)
                    rem[bi] += w

        bt(0, list(cap_u))
        if best_rem_cap is None:
            # This pullout subset is mathematically impossible (exceeds cap_u even at b_lo)!
            continue

        reachable_subsets += 1
        # Total possible removal from q0: best_rem_cap + qbh (since tilde_d1 <= qbh can also divide q0)
        rho0_max = min(q0_hi, best_rem_cap + qbh)
        q0_rem_min = max(F(0), q0_lo - rho0_max)
        q0_rem_max = q0_hi
        rem_disc = [disc_specs[i] for i in range(n_disc) if not ((mask >> i) & 1)]

        ok_cont, n_sub = certify_q0_continuum(rem_disc, q0_rem_min, q0_rem_max, nu_lo, s1, c_target)
        assert ok_cont, f"{box_name}: Phase 2 FAILED at pullout mask={mask:0{n_disc}b} (q0' in [{float(q0_rem_min):.5f}, {float(q0_rem_max):.5f}])!"
        total_subintervals += n_sub

    return {
        "box": box_name,
        "s1": s1,
        "gamma_min": gamma_min,
        "gamma_max": gamma_max,
        "c_req": c_req,
        "c_target": c_target,
        "reachable_subsets": reachable_subsets,
        "total_subintervals": total_subintervals,
    }


def certify_m5_family(name: str, I_lo: list[Fraction], I_hi: list[Fraction], delta0: Fraction):
    print("=" * 84)
    print(f"EXACT RATIONAL CONTINUUM AUDIT: {name}")
    print("=" * 84)
    eps_y = F(1, 10**8)
    delta_lo = -eps_y
    delta_hi = delta0 + eps_y
    b_lo = list(I_lo)
    b_hi = [(F(1) + eps_y) * x for x in I_hi]

    # Exact q0 bounds
    q0_lo = F(1, 2) + delta_lo - sum(b_hi, F(0))
    q0_hi = F(1, 2) + delta_hi - sum(b_lo, F(0))

    # Exact Part I ladder & Prop 2.1 boxes (matching M3UniformCert.lean!)
    eps_main = F(1, 10**7)
    eps_sec = F(2, 10**5)
    U_top = F(1, 2) - F(3) * delta_hi - eps_main
    L_cov = F(1, 2) + F(3) * delta_hi + F(5) * eps_sec - b_lo[3] - b_lo[0]
    M_III = min(q0_lo - F(4) * delta_hi, (sum(b_lo, F(0))) / F(2) - F(2) * delta_hi) - F(1, 10**6)

    # Verify exact m3_hb_k10_five_boxes hypotheses
    assert L_cov <= F(353, 1000)
    assert F(4993, 10000) <= U_top < F(1, 2)
    assert delta_hi <= F(21, 100000)
    assert M_III >= F(164, 1000)
    assert U_top - L_cov > F(1, 7) + F(1, 1000)

    # Certify ALL FOUR boxes {6A, 4A, 5A, 4B} via BR02!
    # (`4C` at nu = b_1 ~ 1/2 is ALREADY certified symbolically in M3UniformCert.lean!)
    boxes = [
        ("6A", U_top / F(3),              (F(1) - U_top) / F(3),           [0, 1, 2, 3], [],     [[3], [2], [1, 0]]),
        ("4A", U_top / F(2),              (F(1) - U_top) / F(2),           [0, 2, 3],    [1],    [[3, 0], [2]]),
        ("5A", (F(4) * U_top - F(1)) / F(3), F(1) - F(4) * U_top / F(3),   [1, 2],       [0, 3], [[1, 2]]),
        ("4B", (F(1) - L_cov) / F(2),     F(2) - F(3) * U_top - M_III,     [1, 2],       [0, 3], [[1, 2]]),
    ]
    for bname, nu_lo, nu_hi, q1_idx, q2_idx, p1_grps in boxes:
        res = certify_br02_box_exact(bname, nu_lo, nu_hi, delta_lo, delta_hi, b_lo, b_hi, q1_idx, q2_idx, p1_grps, q0_lo, q0_hi)
        print(
            f"  [PASS] Box {res['box']:2s} [{float(nu_lo):.6f}, {float(nu_hi):.6f}] | s1={res['s1']} | "
            f"g_min={float(res['gamma_min']):.2e}, g_max={float(res['gamma_max']):.2e}, c_target={float(res['c_target']):.3e} | "
            f"pullouts={res['reachable_subsets']}/16, exact q0'-subintervals={res['total_subintervals']}"
        )

    # Exact rational asymptotic lower density & pure 5-prime PNT coefficient
    sieve_f = F(1) - sum(((I_hi[i] - I_lo[i]) / I_lo[i] for i in range(4)), F(0))
    prod_f = F(1)
    for i in range(4):
        prod_f *= (I_hi[i] - I_lo[i]) / I_hi[i]
    dens = sieve_f * prod_f
    # Pure 5-prime PNT: q0 = p5 in (Y/2, Y], Y >= x^{q0_lo}, log(Y) <= (q0_hi + 0.002) log x => coeff = prod_f / (2 * (q0_hi + 0.002))
    pnt_c = prod_f / (F(2) * (q0_hi + F(2, 1000)))
    print(f"  EXACT RATIONAL LOWER DENSITY = {float(dens):.6e} ({float(dens / F(78, 10**17)):.1f}x Rung 2!)")
    print(f"  EXACT PURE 5-PRIME PNT COEFF = {float(pnt_c):.6e} * x^(1/2+delta0)/log x")
    return dens, pnt_c


def certify_m3_tau4():
    print("\n" + "=" * 84)
    print("EXACT RATIONAL CONTINUUM AUDIT: PIN-FREE 3-FACTOR m = 3 BALANCED tau_4(n) AT delta_0 = 1.5e-3!")
    print("=" * 84)
    delta0 = F(15, 10000)
    eps_y = F(1, 10**8)
    delta_lo = -eps_y
    delta_hi = delta0 + eps_y
    # I_1 = [0.1240, 0.1245], I_2 = [0.1280, 0.1285], arbitrary q0 avoiding I_1 U I_2 (q0 ~ 0.249)
    I_lo = [F(1240, 10000), F(1280, 10000)]
    I_hi = [F(1245, 10000), F(1285, 10000)]
    b_lo = list(I_lo)
    b_hi = [(F(1) + eps_y) * x for x in I_hi]
    q0_lo = F(1, 2) + delta_lo - sum(b_hi, F(0))
    q0_hi = F(1, 2) + delta_hi - sum(b_lo, F(0))
    res = certify_br02_box_exact(
        "tau4_bal",
        F(2499, 10000),
        F(2505, 10000),
        delta_lo,
        delta_hi,
        b_lo,
        b_hi,
        [0, 1],
        [],
        [[1], [0]],
        q0_lo,
        q0_hi,
    )
    print(
        f"  [PASS] Balanced tau_4 [0.2499, 0.2505] | s1={res['s1']} | "
        f"g_min={float(res['gamma_min']):.2e}, g_max={float(res['gamma_max']):.2e}, c_target={float(res['c_target']):.3e} | "
        f"pullouts={res['reachable_subsets']}/4, exact q0'-subintervals={res['total_subintervals']}"
    )
    sieve_f = F(1) - ((I_hi[0] - I_lo[0]) / I_lo[0] + (I_hi[1] - I_lo[1]) / I_lo[1])
    prod_f = ((I_hi[0] - I_lo[0]) / I_hi[0]) * ((I_hi[1] - I_lo[1]) / I_hi[1])
    dens_t4 = sieve_f * prod_f
    assert dens_t4 > F(155, 10**7)
    print(f"  EXACT RATIONAL LOWER DENSITY (m=3 balanced tau_4) = {float(dens_t4):.6e}")


if __name__ == "__main__":
    t0 = time.time()
    # Family A: delta_0 = 5e-5 (100x Rung 2), pin-free lower density > 6.28e-11 (80,500x Rung 2!)
    dens_A, pnt_A = certify_m5_family(
        "FAMILY A: PIN-FREE m = 5 (delta_0 = 5e-5, 100x Rung 2)",
        [F(234, 10000), F(819, 10000), F(1029, 10000), F(1253, 10000)],
        [F(236, 10000), F(821, 10000), F(1031, 10000), F(1255, 10000)],
        F(5, 100000),
    )
    assert dens_A > F(628, 10**13)
    assert pnt_A > F(189, 10**12)

    # Family B: delta_0 = 2e-4 (400x Rung 2), pin-free lower density > 1.02e-13 (131x Rung 2!)
    dens_B, pnt_B = certify_m5_family(
        "FAMILY B: PIN-FREE m = 5 (delta_0 = 2e-4, 400x Rung 2)",
        [F(2348, 100000), F(8248, 100000), F(10298, 100000), F(12488, 100000)],
        [F(2352, 100000), F(8252, 100000), F(10302, 100000), F(12492, 100000)],
        F(2, 10000),
    )
    assert dens_B > F(102, 10**15)
    assert pnt_B > F(304, 10**15)

    # Balanced m = 3 tau_4 check
    certify_m3_tau4()

    print(f"\nALL EXACT RATIONAL CONTINUUM CERTIFICATES PASSED (0 FLOATS IN BOUNDS/PACKINGS) in {time.time() - t0:.2f}s!")
