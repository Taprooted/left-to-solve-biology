"""Exact contraction and first-return checks for tube.json (same folder).

Run with the interpreter and flags in REPORT.md.  Only standard-library
modules and the existing, read-only trap checker are used.  No sampling.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import sys
from types import SimpleNamespace


trap_dir = Path(__file__).resolve().parent
trap = SimpleNamespace(**run_path(str(trap_dir / "trap_check.py")))
add, sub, sc, mul = trap.add, trap.sub, trap.sc, trap.mul
diff, norm, dot = trap.diff, trap.norm, trap.dot
a, d, gamma = trap.a, trap.d, trap.g
r, kappa, theta = trap.rad, trap.rate, trap.tilt
eta = dot(theta, r)
beta = Q(1, 2**19)
unit = 10**6


def require(ok, label):
    if not ok:
        raise trap.Reject(label)


def ceil(q):
    return -((-q) // 1)


def spread(columns):
    return [dot(r, [norm(b[i]) for b in columns]) for i in range(3)]


def section(rows):
    # Exact affine entrance rectangle in (x,H,y). Its normal is B1 x B2.
    end = [Q(x, trap.grid) for x in trap.end(rows[0], -1)]
    center, b1, b2 = end[:3], end[3:6], end[6:]
    normal = [b1[i-2]*b2[i-1] - b1[i-1]*b2[i-2] for i in range(3)]
    widths = [r[0]*abs(x) + r[1]*abs(y) for x, y in zip(b1, b2)]
    gaps, slopes = [], []
    for i, row in enumerate(rows):
        _, C, B, _ = trap.decode(row)
        if i in (0, 26):
            # At fixed transverse coordinates, the signed plane function
            # strictly decreases from zero (0) or down to zero (26).
            drift = spread([list(map(diff, b)) for b in B])
            dev = [norm(diff(p)[1:]) + t for p, t in zip(C, drift)]
            upper = dot(normal, [p[1] for p in C]) + dot(list(map(abs, normal)), dev)
            require(upper < 0, f"chart {i}: section slope")
            slopes.append(upper)
        else:
            j = 1 if i <= 24 else 0  # separate in H, then in x
            gap = (abs(C[j][0] - center[j]) - widths[j]
                   - norm(C[j][1:]) - spread(B)[j])
            require(gap > 0, f"chart {i}: section separation")
            gaps.append(gap)
    return min(gaps), max(slopes)


def secant(row, phase_ratio, low_over_h):
    """Bounds per unit weighted displacement. Same polynomials as trap.check."""
    h, C, B, (E, K, W) = trap.decode(row)
    X, H, Y = C
    low = h * low_over_h
    # trap.check's first ratio is |Cramer numerator| bound / (low*(1-eta)).
    phase_err = phase_ratio * (1-eta)
    require(phase_err < beta-eta, "phase speed")

    de, _, dk = spread(B)
    dw = gamma * (de+dk)
    re = trap.exp_error(X, E, 1, de)
    rk = trap.exp_error(Y, K, trap.scale, dk)
    rw = trap.exp_error(sc(gamma, sub(X, Y)), W, 1, dw)
    # Bounds on |true exponential - central polynomial| on the full box.
    ne, nk, nw = norm(E)*de + re, norm(K)*dk + rk, norm(W)*dw + rw

    D0 = list(map(diff, C))
    DB = [list(map(diff, b)) for b in B]
    D = [[add(DB[j][i], sc(-theta[j], D0[i]), sc(-h*kappa[j], B[j][i]))
          for i in range(3)] for j in range(2)]
    G = mul(K, add([h], sc(a, D0[0])))
    linear = [Q(0)]*3
    for b, f, radius in zip(B, D, r):
        ex = mul(E, b[0])
        linear[0] += radius*norm(add(f[0], sc(-h, b[1]), sc(h*a, ex),
                                     sc(a, mul(K, f[0])), mul(G, b[2])))
        linear[1] += radius*norm(add(f[1], sc(h*a, b[1]), sc(h*(1-d), ex)))
        linear[2] += radius*norm(sub(f[2], sc(h*gamma/a, mul(W, sub(b[0], b[2])))))

    # Pointwise bound on |h F_x(v) - D0_x| from residual_linear.
    dx = spread(D)[0]
    central_x = norm(add(D0[0], sc(-h, H), sc(h*a, E), G))
    rem_x = h*a*re + (h + a*(norm(D0[0])+dx))*rk + a*norm(K)*dk*dx
    fx = dx + central_x + linear[0] + rem_x

    # Secant error for D - h F. First component weighted by 1+a*k(u).
    extra = [h*a*ne*de + (h+a*norm(D0[0]))*nk*dk
             + a*nk*dx + a*fx*(norm(K)+nk)*dk,
             h*(1-d)*ne*de, (h/a)*nw*dw]
    drift = spread(DB)
    eps = [l + t + (eta+beta)*b for l, t, b in zip(linear, extra, drift)]
    speed = [norm(p)+b for p, b in zip(D0, drift)]
    area = list(map(norm, trap.cross(*B)))
    b1, b2 = [list(map(norm, b)) for b in B]
    phase_num = dot(eps, area)
    nums = [trap.detbound(speed, eps, b2), trap.detbound(speed, b1, eps)]
    require(phase_num < low*(beta-eta), "phase difference")

    # Pick a rational certificate, then verify it by strict products only.
    cap = min((h*k*(1-3*beta) - num/(low*radius))/(1+beta)
              for k, num, radius in zip(kappa, nums, r))
    ticks = ceil(unit*cap) - 1
    rate = Q(ticks, unit)
    require(0 < rate, "positive decay")
    require(rate > h*Q(7, 128), "uniform alternative")
    for j in range(2):
        rhs = low*r[j]*(h*kappa[j]*(1-3*beta) - (1+beta)*rate)
        require(nums[j] < rhs, f"transverse difference {j+1}")
    ratios = [nums[j]/(low*h*kappa[j]*r[j]) for j in range(2)]
    return ticks, ratios, eta+phase_err, eta+phase_num/low


def main():
    rows = trap.read_rows()
    require(len(rows) == 27, "expected 27 charts")
    ratios, lows = trap.positive(rows)  # includes all 243 seam comparisons
    print("Trap comparisons:", sum(trap.tests.values()), "seams:", trap.tests["seam equality"])
    gap, slope = section(rows)
    print("First return: min gap >= %d/10^6, max normal slope <= %d/10^6"
          % (gap*unit//1, ceil(slope*unit)))
    require(0 < eta < beta < Q(1, 3), "universal phase constants")
    out = []
    for i, (row, old, low) in enumerate(zip(rows, ratios, lows)):
        try:
            out.append(secant(row, old[0], low))
        except trap.Reject as exc:
            raise trap.Reject(f"chart {i}: {exc}") from exc

    print("| Chart | M_i | Error 1 (ppm) | Error 2 (ppm) |")
    print("|---:|---:|---:|---:|")
    for i, (ticks, errors, _, _) in enumerate(out):
        print("| %d | -%d.%06d | %d | %d |" %
              (i, ticks//unit, ticks%unit, ceil(unit*errors[0]), ceil(unit*errors[1])))
    print("Max phase deviations (speed, secant) <= numerators / 10^9:",
          [ceil(10**9*max(row[j] for row in out)) for j in (2, 3)])
    exponent = Q(-2*sum(row[0] for row in out), unit)
    require(exponent < 0, "return exponent")
    lo, hi = trap.exp0(exponent)
    require(0 < lo <= hi < 1, "return factor")
    print("PASS: 27 strict rates, also M_i < -7 h_i / 128")
    print(f"Product = exp({exponent}), enclosed by [{lo*10**9//1}, {ceil(hi*10**9)}] / 10^9")
    # d(original time)/ds = h/(a*q_s), with 1-beta < q_s < 1+beta.
    total = sum(2*Q(row[0], trap.grid) for row in rows) / a
    print("Original first-return time in (%d, %d) / 10^6" %
          (total*unit//(1+beta), ceil(total*unit/(1-beta))))


if __name__ == "__main__":
    try:
        main()
    except trap.Reject as exc:
        sys.exit("FAIL " + str(exc))
