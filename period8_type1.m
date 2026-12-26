Q := Rationals();

// Construct polynomials g_I and h_I
_<T,x,y> := PolynomialRing(Q, 3);
x0 := x; x1 := y;
x2 := -x0 + x1^2 + T;
x3 := -x1 + x2^2 + T;
x4 := -x2 + x3^2 + T;
x5 := -x3 + x4^2 + T;

R<t,a> := PolynomialRing(Q, 2);
g_I := Evaluate(x5 - x4,[t,a,a]);
h_I := Evaluate(x3 - x2,[t,a,a]);
assert TotalDegree(g_I) eq 16 and Degree(g_I,a) eq 16;

// Construct polynomial F_I
F_I := R!1;
for fac in Factorization(g_I) do
    f := fac[1];
		if not IsDivisibleBy(h_I, f) then
		  F_I *:= (Q!LeadingCoefficient(f, 2))^-1 * f;
		end if;
end for;
assert Degree(F_I, a) eq 12;

// Proposition 4.5: there is no t_0 in Q for which H_{t_0} has a
// rational 8-cycle of type I.

// The curve D_I, absolutely irreducible of genus 2
A2 := AffineSpace(R);
D_I := Curve(A2, F_I);
assert IsAbsolutelyIrreducible(D_I) and Genus(D_I) eq 2;

// Birational map phi : D_I -> X_1(16)
ok, Hc, phi := IsHyperelliptic(D_I);
assert ok;
P<x> := PolynomialRing(Q);
X16 := HyperellipticCurve(x*(x^2 + 1)*(x^2 + 2*x - 1));
ok, iso := IsIsomorphic(Hc, X16);
assert ok;
phi := phi * iso;

// X_1(16)(Q): the six rational cusps
J := Jacobian(X16);
assert RankBound(J) eq 0;
pts := Chabauty0(J);
assert #pts eq 6;

// Base locus of phi
assert IsEmpty(RationalPoints(BaseScheme(phi)));

// Fibers over the rational points of X_1(16)
for p in pts do
    fib := Pullback(phi, p);
    assert IsEmpty(RationalPoints(fib));
end for;
