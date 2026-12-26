Q := Rationals();

// Construct polynomials g_II and h_II
_<T,x,y> := PolynomialRing(Q, 3);
x0 := x; x1 := y;
x2 := -x0 + x1^2 + T;
x3 := -x1 + x2^2 + T;
x4 := -x2 + x3^2 + T;
x5 := -x3 + x4^2 + T;

R<t,a> := PolynomialRing(Q, 2);
g_II := Evaluate(2*x5 - x4^2 - T,[t,a,(a^2 + t)/2]);
h_II := Evaluate(2*x3 - x2^2 - T,[t,a,(a^2 + t)/2]);
assert TotalDegree(g_II) eq 32 and Degree(g_II,a) eq 32;

// Construct polynomial F_II
F_II := R!1;
for fac in Factorization(g_II) do
    f := fac[1];
		if not IsDivisibleBy(h_II, f) then
		  F_II *:= (Q!LeadingCoefficient(f, 2))^-1 * f;
		end if;
end for;
assert Degree(F_II, a) eq 24;

// Proposition 4.6: there is no t_0 in Q for which H_{t_0} has a
// rational 8-cycle of type II.

// The curve D_II, absolutely irreducible of genus 9
A2 := AffineSpace(R);
D_II := Curve(A2, F_II);
assert IsAbsolutelyIrreducible(D_II) and Genus(D_II) eq 9;

// The involution tau on D_II
a_prime := Evaluate(x4, [t,a,(a^2 + t)/2]);
tau := map<D_II->D_II | [t,a_prime]>;
assert tau*tau eq IdentityMap(D_II);

// t and f = a + a' are tau-invariant
f := a + a_prime;
assert IsDivisibleBy(Evaluate(f, [t, a_prime]) - f, F_II);

// Quotient by tau
A2S := AffineSpace(Q,2);
lambda := map< D_II -> A2S | [t, a + a_prime] >;
D_IIplus := Curve(Image(lambda));
assert IsAbsolutelyIrreducible(D_IIplus) and Genus(D_IIplus) eq 3;
lambda := map< D_II -> D_IIplus | [t, a + a_prime] >;
assert Degree(ProjectiveClosure(lambda)) eq 2;

// Birational map psi : D_IIplus -> X_II
P<x> := PolynomialRing(Q);
XII := HyperellipticCurve(x^8 - 4*x^6 - 8*x^5 + 64*x^3 - 128*x + 64);
ok, Hc, psi := IsHyperelliptic(D_IIplus); assert ok;
ok, iso := IsIsomorphic(Hc, XII); assert ok;
psi := psi * iso;

// X_II(Q): rank bound by 2-descent; the points themselves come from
// Chabauty-Coleman (Balakrishnan-Tuitman code, run separately)
J := Jacobian(XII);
assert RankBound(J) eq 2;
X_II_pts := Points(XII: Bound:=1000); assert #X_II_pts eq 10;

// Rational points of D_IIplus: base locus of psi, and fibers over X_II(Q)
assert IsEmpty(RationalPoints(BaseScheme(psi)));
D_plus_pts := {@ @};
for p in X_II_pts do
    fib := Pullback(psi, p);
    D_plus_pts join:= RationalPoints(fib);
end for;
D_plus_pts;

// None of them lifts to a rational point of D_II
for pt in D_plus_pts do
    fib := Pullback(lambda, pt);
    assert IsEmpty(RationalPoints(fib));
end for;
