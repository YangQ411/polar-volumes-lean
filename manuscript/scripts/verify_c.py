"""Exact checks for Appendix C. Run with Python 3 and SymPy 1.14.0."""
# Apache-2.0 (see LICENSE).

from itertools import combinations
from math import prod

from sympy import (Matrix, Poly, QQ, Rational as Q, cancel, diff, expand,
                   resultant, symbols)

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")

x, y, z, s, t = symbols("x y z s t")
W = Matrix([[0, 0], [1, 0], [3, 1], [1, 2]])
L = [2*x-y, y, 1-x+2*y, 5-x-2*y]
D, N = prod(L), 5-x+8*y
K = Matrix(L).jacobian([x, y])
U0, U2, V1, V3 = 4*L[0], 10*L[2], 20*L[1], 2*L[3]


def geometry():
    """Build the cells from the oriented slacks, then check both charts."""
    cells, turns = [], []
    ccw = Matrix([[0, -1], [1, 0]])
    for i, (a, b) in enumerate(W.tolist()):
        j = (i+1) % 4
        for k, form in enumerate(L):
            value = form.subs({x: a, y: b})
            assert (value == 0 if k in (i, j) else value > 0)
        turns.append(K[[i, j], :].det())
        cells.append(turns[i]*L[(i+2) % 4]*L[(i+3) % 4])
        rotated = ccw*(K.row(j).T*L[i] - K.row(i).T*L[j])
        assert rotated.expand() == turns[i]*Matrix([a-x, b-y])
    A = expand(sum(cells))
    assert turns == [2, 1, 4, 5] and A == 2*N == U0+U2 == V1+V3
    assert (W.T*Matrix(cells) - A*Matrix([x, y])).expand().is_zero_matrix
    assert expand(5*cells[0]*cells[2] - 8*cells[1]*cells[3]) == 0
    assert 4*A + U0 - 3*V1 == 40
    assert all(expand(40*f-g) == 0 for f, g in zip(cells, [
        4*U2*V3, 5*U0*V3, 2*U0*V1, U2*V1]))

    M = Matrix([[1, 1, 1, 1], [2, 6, 1, 3]])
    rhs = Matrix([6, 16])
    c0 = Matrix(L).subs({x: 0, y: 0})
    assert min(M) > 0 and M*Matrix(L) == rhs and M.rank() == K.rank() == 2
    slopes = [M[1, i]/M[0, i] for i in range(4)]
    assert sorted(slopes) == [1, 2, 3, 6] and 2 < rhs[1]/rhs[0] < 3
    for pair in combinations(range(4), 2):
        rest = sorted(set(range(4)).difference(pair))
        assert abs(K[list(pair), :].det()) == abs(M[:, rest].det()) > 0
    # In the kernel coordinates with B = K, the projection is affine.
    assert K.T*c0 == Matrix([-6, -8]) and K.T*K == Matrix([[6, -2], [-2, 10]])
    y1, y2 = K.T*Matrix(L)
    assert 28*N == 342 + 3*y1 + 23*y2
    return cells


def statistical_chart():
    xi, zeta = symbols("xi zeta")
    numer = Matrix([4, 5*xi, 2*xi*zeta, zeta])
    M = sum(numer)  # Scale H and M by 40 throughout this chart.
    assert cancel(M.subs({xi: s/(1-s), zeta: t/(1-t)})*(1-s)*(1-t)) == 4+s-3*t
    p = numer/M
    assert cancel(5*p[0]*p[2]-8*p[1]*p[3]) == 0
    # Both entire omitted rulings and the two displayed representatives.
    for var, other, scale, point, value, cells in [
        (xi, zeta, -1, (5, 0), -Q(1, 2), [-8, 10, -2, 1]),
        (zeta, xi, 3, (-Q(1, 3), -Q(2, 3)), -Q(4, 3), [-4, Q(20, 3), -Q(8, 3), 1])
    ]:
        assert M.subs(var, -1) == scale*(1+other)
        line = p.subs(var, -1)
        assert (W.T*line).applyfunc(cancel) == Matrix(point)
        at = dict(zip((x, y), point))
        assert N.subs(at) == 0
        assert [i for i, form in enumerate(L) if form.subs(at) == 0] == (
            [1, 3] if var == xi else [0, 2])
        assert line.subs(other, value) == Matrix(cells) and sum(cells) == 1 and all(cells)

    u = symbols("u0:4")
    q = -sum(u)
    beta = Matrix([q + u[i-1] + u[i] for i in range(4)])
    assert beta[0]+beta[2] == beta[1]+beta[3] == q
    assert beta.jacobian(u).nullspace() == [Matrix([-1, 1, -1, 1])]
    for var, i in [(xi, 1), (zeta, 3)]:
        score = sum(a*var*diff(b, var)/b for a, b in zip(u, p))
        assert cancel(score - u[i]-u[2]-q*(p[i]+p[2])) == 0
    r, w, tau, lam = symbols("r w tau lambda")
    F = tau*(1-r-w+tau) - lam*(r-tau)*(w-tau)
    disc = (1+(lam-1)*(r+w))**2 + 4*lam*(1-lam)*r*w
    assert expand(Poly(F, tau).discriminant()-disc) == 0
    assert expand(disc.subs({r: Q(1, 2), w: Q(1, 2)})) == lam
    assert expand(F.subs(lam, 1)) == tau-r*w


def elimination():
    """Check the symbolic eliminant and its specialization to the polar form."""
    h, i, j, m, B, C, a, c = symbols("h i j m B C a c")
    H = h+i*s+j*t
    F1 = m*i*s*(s-1)-(B*s-a)*H
    F2 = m*j*t*(t-1)-(C*t-c)*H
    P, R = F1.subs(t, 0), j*(B*s-a)
    quartic = m*j*P*(P-R)-(C*P-c*R)*m*i*j*s*(s-1)
    assert expand(F1-P+R*t) == 0 and cancel(R**2*F2.subs(t, P/R)-quartic) == 0
    assert expand(Poly(quartic, s).LC()+(B+C-m)*m*j*(m-B)*i**2) == 0
    assert cancel((quartic-(m-C)*j*P**2).subs(s, a/B)) == 0
    polar = {h: 4, i: 1, j: -3, m: 3, B: 2, C: 2, a: 1, c: 1}
    g = s**4-2*s**3-26*s**2+21*s-4
    assert expand(quartic.subs(polar)) == 9*g
    assert resultant(F1.subs(polar), F2.subs(polar), t) == 9*g
    assert Poly(g, s, modulus=2).diff().is_one


def check_projection(q, beta, multiplicity, f, lift):
    """Compare the cleared equations with the lifted roots and boundary factors."""
    equations = []
    for v in (x, y):
        form = q*D*diff(N, v) - N*sum(
            b*diff(slack, v)*prod(L[:i]+L[i+1:])
            for i, (b, slack) in enumerate(zip(beta, L)))
        assert Poly(form.subs(y, lift), x, domain=QQ).rem(f).is_zero
        equations.append(form.subs(x, z-3*y))
    # The projection z = x + 3y separates all six support crossings.
    boundary = z*(z-1)*(z-6)*(z-7)*((z-5)*(3*z+7))**multiplicity
    residual = resultant(f.as_expr(), z-x-3*lift, x)
    actual = Poly(resultant(*equations, y), z, domain=QQ)
    assert actual.degree() == 16
    assert actual.monic() == Poly(boundary*residual, z, domain=QQ).monic()
    assert Poly(boundary*residual, z).sqf_part().degree() == 6+f.degree()


def data_rows(cells):
    for u, target, intercept, disc in [
        ((2, 3, 5, 7), [867, -4505, 4868], Q(44, 17), 119**2*241),
        ((11, 101, 13, 19), [2592, -12204, 10925], Q(35, 24), 36**2*13*29*73),
        ((23, 7, 19, 47), [72, -327, 283], Q(7, 3), 15**2*113)
    ]:
        r, w = [Q(u[0]+u[i], sum(u)) for i in (1, 3)]
        tau = x-3+2*r+2*w
        p = [tau, r-tau, 1-r-w+tau, w-tau]
        lift = intercept-x
        assert W.T*Matrix(p) == Matrix([x, lift])
        f = Poly(8*p[1]*p[3]-5*p[0]*p[2], x, domain=QQ)
        primitive = f.clear_denoms(convert=True)[1].primitive()[1]
        assert primitive.all_coeffs() == target and primitive.discriminant() == disc
        assert f.is_irreducible
        for form in p + L + [N]:
            g = Poly(form.subs(y, lift), x, domain=QQ)
            assert g.degree() == 1 and g.gcd(f).is_one
        for cell, prob in zip(cells, p):
            assert Poly((cell-2*N*prob).subs(y, lift), x, domain=QQ).rem(f).is_zero
        beta = [u[i-1]+u[i]-sum(u) for i in range(4)]
        check_projection(-sum(u), beta, 5, f, lift)
        print("Data", u, primitive.as_expr(), "discriminant", disc)


def polar_lift():
    P = 81*x**4-639*x**3+1573*x**2-1201*x+58
    Y = (81*x**3-486*x**2+719*x-106)/192
    f = Poly(P, x, modulus=7).monic()
    assert f.as_expr() == x**4+3*x**3+3*x**2-x-3
    R = Poly(x**49-x, x, modulus=7).rem(f)
    assert R.as_expr() == 3*x**3+2*x**2+x-3
    assert (Poly(1-2*x, x, modulus=7)*f + Poly(3*x**2+2*x+1, x, modulus=7)*R).is_one
    px = Poly(P, x, domain=QQ)
    for form in L + [N]:
        g = Poly(form.subs(y, Y), x, domain=QQ)
        assert g.degree() == 3 and g.gcd(px).is_one
    check_projection(1, [1]*4, 4, px, Y)
    print("Polar quartic", P)


if __name__ == "__main__":
    cells = geometry()
    statistical_chart()
    elimination()
    data_rows(cells)
    polar_lift()
    print("Appendix C checks passed.")
