"""Arithmetic certificates for Section 2 and Appendix A. Run with Python and SymPy."""
# Copyright Yang Qu. Apache-2.0 (see LICENSE).
# Adapted from the four-diagram verifier. P is P_11 in the article.
# The quadrilateral W and the lattice illustration are additional checks.

from math import gcd, prod

from sympy import Matrix, Poly, QQ, Rational, factor_list, floor, resultant, symbols

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")

t, x, y, z = symbols("t x y z")


def poly(coeffs):
    """From integer coefficients listed in ascending order."""
    return Poly.from_list(list(reversed(coeffs)), t, domain=QQ)


# Each row gives the vertices in counterclockwise order, generator polynomial,
# isolating endpoints k/m and (k+1)/m, reduction prime, homogeneous center
# (X,Y,W) and normalized volume U/V. All lists start at degree zero.
co = [136746, 32136, -21227, -5160, -144]
bp = [-13476, 19166, 84688, 113896, 51113, -43841, -52410, -20736, 19440]
cp = [-4382, -48179, 360756, -871282, 1266566, 5923596, 2427408, -1609632, -1224720]
dp = [176400, -307440, -2354352, 765852, 2186827, -3081392, -1310925, 2402352, -74547]
examples = {
    "Q": (
        [(-1, 0), (-1, -1), (1, 0), (0, 1)],
        [3, 8, 1], (-4, 10), 5,
        ([0, 1], [0], [3]), ([98, 13], [324])
    ),
    "H": (
        [(1, 3), (0, 2), (0, 1), (1, 0), (2, 0), (2, 1)],
        [1, 0, -6, 2], (442, 1000), 5,
        ([1], [0, 3], [1]), ([20, 52, -20], [243])
    ),
    "O": (
        [(-1, -2), (0, -1), (1, 3), (0, 2), (-1, -1)],
        [419904, 2421738, 2191212, 502308, -128349, -63651, -3451, 1297, 144],
        (-212, 1000), 5,
        ([0] + co, [177336, 48222, -163896, -91484, -11567], [3*c for c in co]),
        ([12308208, 9051079, 872765, -620397, -110160],
         [56127168, -12691161, -8215452, 8232615, 2217342])
    ),
    "P": (
        [(0, 0), (1, 0), (3, 1), (2, 4), (0, 1)],
        [-1058400, 2681280, 20696256, -17137176, -134353466, -116153502,
         73638846, 119959623, 25920, -37931328, -5038848, 4723920],
        (1553, 1000), 23,
        ([0] + bp, [-1200, 8312, 7312, -7360, -2678, -6596, -17889, 25119, -5670], bp),
        ([2*c for c in cp], [27*d for d in dp])
    )
}


def bounds(f, interval):
    """Rational interval Horner evaluation."""
    lo = hi = 0
    for c in f.all_coeffs():
        terms = [a*b + c for a in (lo, hi) for b in interval]
        lo, hi = min(terms), max(terms)
    return lo, hi


def diagram(vertices):
    """Recover the slacks L, turns w, and 27 times the ratio as N/D."""
    n = len(vertices)
    edges = [(c-a, d-b) for (a, b), (c, d) in zip(vertices, vertices[1:]+vertices[:1])]
    L, w = [], []
    for i, ((a, b), (u, v)) in enumerate(zip(vertices, edges)):
        assert gcd(u, v) == 1
        for j, (c, d) in enumerate(vertices):
            s = u*(d-b) - v*(c-a)
            assert s == 0 if j in (i, (i+1) % n) else s > 0
        L.append(u*(y-b) - v*(x-a))
        w.append(edges[i-1][0]*v - edges[i-1][1]*u)
    assert min(w) == 1
    D = prod(L)
    N = sum(w[i]*prod(L[j] for j in range(n) if j not in (i, (i-1) % n))
            for i in range(n)).expand()
    print("  L =", L, "  w =", w, "  N =", N)
    return L, N, D


def elimination(name, gradient, D, f):
    """Check the two line restrictions or eliminate y in the two pentagons."""
    if name in ("Q", "H"):
        point = {x: t/3, y: 0} if name == "Q" else {x: 1, y: 3*t}
        factors = [g.subs(point).factor() for g in gradient]
        print("  Restricted gradient numerators =", factors)
        return
    x0 = t/3 if name == "O" else t
    F, G, J = (a.subs(x, x0) for a in [*gradient, D])
    R = Poly(resultant(F, G, y), t, domain=QQ).exquo(f)
    _, factors = factor_list(R.as_expr(), t)
    print("  Other resultant factors (factor, multiplicity) =", factors)
    for h, _ in factors:
        assert h.as_poly(t).degree() == 1
        root = -h.subs(t, 0)/h.coeff(t)
        A, B, C = (Poly(a.subs(t, root), y, domain=QQ) for a in (F, G, J))
        assert (C**2).rem(A.gcd(B)).is_zero


def field(f, p, U, V):
    """Frobenius irreducibility test and the scalar power determinant mod p."""
    n = f.degree()
    F = Poly(f.as_expr(), t, modulus=p)
    T = Poly(t, t, modulus=p)
    assert F.degree() == n and f.content() == 1
    # Degrees 2, 3, 8, 11 are prime powers. One proper iterate suffices.
    k = {2: 1, 3: 1, 8: 4, 11: 1}[n]
    a = T
    for i in range(1, n+1):
        a = (a**p).rem(F)
        if i == k:
            assert (a-T).gcd(F).is_one
            print("  Frobenius iterate", k, "mod", p, "=", [a.nth(j) % p for j in range(n)])
    assert a == T
    A, B = (Poly(g.as_expr(), t, modulus=p) for g in (U, V))
    r = (A*B.invert(F)).rem(F)
    powers = [Poly(1, t, modulus=p)]
    for _ in range(1, n):
        powers.append((powers[-1]*r).rem(F))
    M = Matrix([[g.nth(i) % p for g in powers] for i in range(n)])
    det = M.det() % p
    assert det != 0
    print("  rho mod", p, "=", list(M[:, 1]), "  power determinant mod", p, "=", det)
    H = Poly(resultant(f.as_expr(), z*V.as_expr()-U.as_expr(), t), z).primitive()[1]
    assert H.degree() == n
    print("  Primitive polynomial of rho =", (H if H.LC() > 0 else -H).as_expr())


def rounded(f, interval, quotients, digits=9):
    """Certify the drawing coordinates and ratio rounded to nearest."""
    a, b = interval
    for _ in range(80):
        mid = (a+b)/2
        if f.eval(a)*f.eval(mid) < 0:
            b = mid
        else:
            a = mid
    scale = 10**digits
    for A, B in quotients:
        values = {floor(u*scale/v + Rational(1, 2))
                  for u in bounds(A, (a, b)) for v in bounds(B, (a, b))}
        assert len(values) == 1
        value = int(values.pop())
        sign = "-" if value < 0 else ""
        yield f"{sign}{abs(value)//scale}.{abs(value)%scale:0{digits}d}"


def verify(name, vertices, coeffs, endpoints, p, center, ratio):
    print(name, "vertices =", vertices)
    f = poly(coeffs)
    X, Y, W = map(poly, center)
    U, V = map(poly, ratio)
    k, m = endpoints
    interval = Rational(k, m), Rational(k+1, m)
    assert f.eval(interval[0])*f.eval(interval[1]) < 0
    lo, hi = bounds(f.diff(), interval)
    assert lo*hi > 0
    print("  Root interval =", interval, "  derivative sign =", "+" if lo > 0 else "-")
    L, N, D = diagram(vertices)
    gradient = [(N.diff(v)*D - N*D.diff(v)).expand() for v in (x, y)]
    elimination(name, gradient, D, f)

    # Homogenize only after taking both partial derivatives.
    def substitute(g):
        a = Poly(g, x, y)
        return sum(c*X**i*Y**j*W**(a.total_degree()-i-j) for (i, j), c in a.terms())

    slacks = [substitute(g) for g in L]
    assert all(bounds(g, interval)[0] > 0 for g in (W, V, *slacks))
    if name in ("O", "P"):
        limits = [lo, bounds(W, interval)[0], bounds(V, interval)[0],
                  min(bounds(g, interval)[0] for g in slacks)]
        targets = {"O": [1500000, 387000, 58000000, 359000],
                   "P": [350000000, 17600, 356000000, 27400]}
        assert all(a >= b for a, b in zip(limits, targets[name]))
        print("  Lower bounds, rounded down =", list(map(floor, limits)))
    assert all(substitute(g).rem(f).is_zero for g in gradient)
    e = len(L) - Poly(N, x, y).total_degree()
    assert (W**e*substitute(N)*V - 27*U*prod(slacks)).rem(f).is_zero
    field(f, p, U, V)

    # A common nonzero factor W/3 converts the Reeb frequencies to X,Y,W.
    assert max(g.degree() for g in (X, Y, W)) < f.degree()
    rows = [0, 2, X.degree()] if name in ("O", "P") else [0, 1]
    cols = [0, 2] if name == "Q" else list(range(len(rows)))
    if name == "Q":
        assert Y.is_zero
    if name == "H":
        assert X == W
    det = Matrix([[(X, Y, W)[j].nth(i) for j in cols] for i in rows]).det()
    assert det != 0
    print("  Frequency minor (zero-based) rows", rows, "columns", cols, "=", det)
    print("  Rounded x, y, rho =", *rounded(f, interval, [(X, W), (Y, W), (U, V)]))



def quadrilateral():
    """Scalar certificate in Appendix A, with no real root selection."""
    p = symbols("p")
    a, b, c, d = y, 1-x+2*y, 5-x-2*y, 2*x-y
    N = 5-x+8*y
    assert (c*d+4*d*a+5*a*b+2*b*c-2*N).expand() == 0
    X = -1/N+1/b+1/c-2/d
    Y = 8/N-1/a-2/b+2/c+1/d
    P, q, T = 10*a/N, 2*d/N, 20/N
    assert (T*(2*P-1)-9*P*(1-P)-10*a*c*((1+3*x)*X+(2+3*y)*Y)/N**2).cancel() == 0
    assert (3*q*(1-q)-T*(1-2*q)-10*b*d*((5-x)*X-y*Y)/N**2).cancel() == 0
    e, Q, w = 2*p-1, 4-2*p-3*p**2, p*(1-p)
    R = e-Q
    G = Poly(Q*R-3*w*(R-Q), p)
    assert G.as_expr() == 9*p**4-18*p**3-26*p**2+53*p-20
    A, B = 80*e*(R-Q), 243*w
    H = Poly(1024000*z**4+8294400*z**3-16956000*z**2-24485652*z-1594323, z)
    assert Poly(sum(H.nth(i)*B**i*A**(4-i) for i in range(5)), p).rem(G).is_zero
    F = Poly(H.as_expr(), z, modulus=7)
    assert F.degree() == 4
    S = Poly(z**49, z, modulus=7).rem(F)
    assert S.as_expr() == -3*z**3+z**2-z-3
    assert (S-Poly(z,z,modulus=7)).gcd(F).is_one
    print("W: scalar degree four verified.")


def bend():
    """Integral sites in the bending illustration, at the two stated scales."""
    for L in (0, 1):
        points = [(0,1),(0,0),(1,0),(2,3+18*L),(3,9+54*L)]
        for i, (a,b) in enumerate(points):
            c,d = points[(i+1) % len(points)]
            assert gcd(c-a,d-b)==1
            for j,(u,v) in enumerate(points):
                if j not in (i,(i+1) % len(points)):
                    assert (c-a)*(v-b) > (d-b)*(u-a)
        if L:
            assert all(v>12*(u-1) for u,v in points[3:])
    print("Bending illustration verified.")


if __name__ == "__main__":
    for label, data in examples.items():
        verify(label, *data)
    quadrilateral()
    bend()
    print("All arithmetic checks passed.")
