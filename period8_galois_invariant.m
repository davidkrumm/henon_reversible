// Section 4.4: a one-parameter family of Galois-invariant 8-cycles of type I.

// Defines Q, R<t,a>, x4, F_I, and D_I
load "period8_type1.m";

// D_I / tau_I is a rational curve
a_prime := Evaluate(x4, [t,a,a]);
A2S<tt,SS> := AffineSpace(Q, 2);
lambda := map< D_I -> A2S | [t, a + a_prime] >;
D_Iplus := Curve(Image(lambda));
assert Genus(D_Iplus) eq 0;
assert #PointSearch(D_Iplus,10^4) eq 27;

// Example: a Galois-invariant 8-cycle of H_{1,t0} for t0 = -67/48,
// defined over Q(sqrt(-15))

_<X> := PolynomialRing(Rationals());
K<s> := NumberField(X^2 + 15);
conj := hom< K -> K | -s >;
t0 := -67/48;
H := func< p | <p[2], -p[1] + p[2]^2 + t0> >;

// a_0, ..., a_3, followed by their conjugates a_4, ..., a_7
a := [K | (-6+s)/12, (-6+s)/12, (-9-2*s)/12, (-9+2*s)/12];
a cat:= [conj(c) : c in a];

// The points (a_i, a_{i+1}), with indices modulo 8
pts := [ <a[i], a[(i mod 8) + 1]> : i in [1..8] ];

// They are distinct and are permuted cyclically by H, so they form an 8-cycle
assert #Set(pts) eq 8;
assert forall{ i : i in [1..8] | H(pts[i]) eq pts[(i mod 8) + 1] };

// Conjugation acts on the cycle as H^4
assert forall{ p : p in pts | <conj(p[1]), conj(p[2])> eq H(H(H(H(p)))) };