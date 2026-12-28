// Propositions 4.9 and 4.10: the curve Z of non-symmetric 8-cycles.

Q := Rationals();
P<t,x,y,U,V> := PolynomialRing(Q, 5);

// x_i and x_{-i}
xp := [x, y];
for i in [3..6] do Append(~xp, -xp[i-2] + xp[i-1]^2 + t); end for;
xn := [y, x];
for i in [3..6] do Append(~xn, -xn[i-2] + xn[i-1]^2 + t); end for;
x_pos := func< i | xp[i+1] >;                       // x_i
x_neg := func< i | xn[i+2] >;                       // x_{-i}

// The ideal I = (x_8 - x, x_9 - y) of Per(8), extended to Q[t,x,y,U,V].
// By the recurrence, the ideal (x_{k+8} - x_k, x_{k+9} - x_{k+1}) is the same for
// all k; k = -4 gives the generators x_4 - x_{-4} and x_5 - x_{-3} of lower degree.
I := ideal< P | x_pos(4) - x_neg(4), x_pos(5) - x_neg(3) >;

// u and theta, writing each index mod 8 by its representative in [-3..4];
// this does not change them modulo I, since x_{i+8} - x_i lies in I
xs := [ x_pos(i) : i in [0..4] ] cat [ x_neg(3), x_neg(2), x_neg(1) ];
X := func< i | xs[(i mod 8) + 1] >;                 // x_i, with i read mod 8

u := &+xs;
theta := &+[ X(i)*X(i+1)*X(i+3) - X(i)*X(i+2)*X(i+3) : i in [0..7] ];

// J = (I + (U - u, V - theta)) meet Q[t,U,V]
time J := EliminationIdeal(I + ideal< P | U - u, V - theta >, {t,U,V});

// Move J to Q[t,U,V] and saturate with respect to V
R<T,Uc,Vc> := PolynomialRing(Q, 3);
h := hom< P -> R | [T, 0, 0, Uc, Vc] >;
JR := ideal< R | [h(g) : g in Basis(J)] >;
Js := Saturation(JR, Vc);                   // ideal of Z'

// Z' has degree 12 over the t-line
F<s> := FunctionField(Q);
RF<UF,VF> := PolynomialRing(F, 2);
gen := hom< R -> RF | s, UF, VF >;
assert QuotientDimension(Radical(ideal< RF | [gen(f) : f in Basis(Js)] >)) eq 12;

// Construct Z' = Z. Check that Z is an absolutely irreducible
// curve of genus 8 and find a birational map psi: Z --> W
A3 := AffineSpace(R);
Z := Curve(A3, Js);
assert IsAbsolutelyIrreducible(Z);
assert Genus(Z) eq 8;
ok, Hc, psi := IsHyperelliptic(Z);
assert ok;

Pm<m> := PolynomialRing(Q);
f := -m^17 - 24*m^16 - 56*m^15 + 104*m^14 + 420*m^13 + 76*m^12 - 880*m^11
     - 772*m^10 + 154*m^9 + 384*m^8 + 712*m^7 + 896*m^6 - 124*m^5 + 332*m^4
     - 224*m^3 + 28*m^2 - m;
W := HyperellipticCurve(f);
ok, iso := IsIsomorphic(Hc, W);
assert ok;
psi := psi * iso;

// The proof that W(Q) has exactly six points is in the file genus8_chabauty.m.
Wpts := Points(W : Bound:=10^5); assert #Wpts eq 6;

// Z(Q) is empty. A rational point of Z either lies in the base
// scheme of psi or maps to one of the six points of W(Q); neither occurs.
assert IsEmpty(RationalPoints(BaseScheme(psi)));
for p in Wpts do
    fib := Pullback(psi, p);
    assert IsEmpty(RationalPoints(fib));
end for;
