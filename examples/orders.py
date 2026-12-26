"""A reproducible example for the one-letter seed 0. Python 3.10+, standard library.

Every equality and inequality tested below uses integer arithmetic. Decimal values
are displays only. A triple (a,b,c) represents a + b*r + c*r^2 with r^3 = r+1.
The record is evaluated from position counts, independently of the price ratio.
"""
from decimal import Decimal, getcontext

ZERO = (0, 0, 0)
ONE = (1, 0, 0)
R = (0, 1, 0)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mul(x, y):
    a, b, c = x
    d, e, f = y
    return (a*d+b*f+c*e, a*e+b*d+b*f+c*e+c*f, a*f+b*e+c*d+c*f)


def det(x, y):
    return minus(mul(x[0], y[1]), mul(x[1], y[0]))


def gram(x, y):
    def sq(z):
        return plus(mul(z[0], z[0]), mul(z[1], z[1]))
    diff = tuple(minus(a, b) for a, b in zip(x, y))
    twice = minus(plus(sq(x), sq(y)), sq(diff))
    assert all(t % 2 == 0 for t in twice)
    return tuple(t//2 for t in twice)


def minor(x, y):
    return minus(mul(gram(V[0], x), gram(V[1], y)),
                 mul(gram(V[0], y), gram(V[1], x)))


def site(counts):
    return tuple(tuple(sum(counts[i]*V[i][j][k] for i in range(3))
                       for k in range(3)) for j in range(2))


def statistic(x, y):
    # Heron's expression, rewritten in squared distances.
    h = minus(mul(gram(x, x), gram(y, y)), mul(gram(x, y), gram(x, y)))
    assert h == mul(det(x, y), det(x, y))
    return h


V = [(ONE, ZERO), (minus(ZERO, R), ONE), (ONE, minus(ZERO, R))]
PAIRS = [(0, 1), (1, 2), (2, 0)]
K = [minor(V[i], V[j]) for i, j in PAIRS]
assert K == [ONE, (-1, 0, 1), R]


def join(x, y):
    # Store populations and the three antisymmetric scattered pair counts.
    a, p = x
    b, q = y
    cross = tuple(a[i]*b[j]-a[j]*b[i] for i, j in PAIRS)
    return plus(a, b), plus(plus(p, q), cross)


def record(tile):
    return tuple(sum(t*w for t, w in zip(tile[1], col)) for col in zip(*K))


# The root is bracketed between L/M and (L+1)/M. The cubic is increasing there.
M = 10**110
L, U = M, 2*M
while U-L > 1:
    m = (L+U)//2
    if m**3 < (m+M)*M*M:
        L = m
    else:
        U = m
assert L**3 < (L+M)*M*M and U**3 > (U+M)*M*M


def bounds(x):
    a, b, c = x
    lo = a*M*M + min(b*L, b*U)*M + min(c*L*L, c*U*U)
    hi = a*M*M + max(b*L, b*U)*M + max(c*L*L, c*U*U)
    return lo, hi


def display(x):
    lo, hi = bounds(x)
    assert hi-lo < 10**160
    value = Decimal(lo+hi)/(2*M*M)
    return f"{value:+.10E}" if value else "0"


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    getcontext().prec = 65
    tiles = [(a, ZERO) for a in [ONE, R, (0, 0, 1)]]
    for n in range(101):
        tiles.append(join(tiles[n], tiles[n+1]))
    gaps, prices = [], []
    print("tick    length     forward minus length      reverse minus length      order gap")
    for n in range(101):
        x, y = tiles[n:n+2]
        t = sum(y[0])
        f = record(join(x, y))
        b = record(join(y, x))
        gap = minus(f, b)
        h = statistic(site(x[0]), site(y[0]))
        assert bounds(gap)[0] > 0 and bounds(h)[0] > 0
        if n:
            assert mul(gap, R) == gaps[-1]
            assert mul(h, mul(R, R)) == prices[-1]
            assert mul(mul(gaps[-1], gaps[-1]), h) == mul(mul(gap, gap), prices[-1])
        gaps.append(gap)
        prices.append(h)
        errors = [minus(z, (t, 0, 0)) for z in (f, b)]
        for e in errors:
            lo, hi = bounds(e)
            assert max(-lo, hi)*10**n <= 5280*9**n*M*M
            if n >= 88:
                assert -M*M < 2*lo <= 2*hi < M*M
        if n in (0, 4, 12, 20, 40, 88, 100):
            print(f"{n:4} {t:13} {display(errors[0]):>22} "
                  f"{display(errors[1]):>22} {display(gap):>20}")
    print("Verified 101 ticks for seed 0. The Lean theorem covers every legal seed.")


if __name__ == "__main__":
    main()
