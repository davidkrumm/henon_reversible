// Lemma 4.7(a): for all but finitely many t_0, H_{1,t_0} has
// exactly 30 cycles of length 8: 6 of type I, 12 of type II, 12 non-symmetric.

Q := Rationals();
St<t,z,y> := PolynomialRing(Q, 3);

// x_i and x_{-i}, with x = z - 2y
xp := [z - 2*y, y];                                 // x_0, x_1, ..., x_5
for i in [3..6] do Append(~xp, -xp[i-2] + xp[i-1]^2 + t); end for;
xn := [y, z - 2*y];                                 // x_1, x_0, x_{-1}, ..., x_{-4}
for i in [3..6] do Append(~xn, -xn[i-2] + xn[i-1]^2 + t); end for;
x_pos := func< i | xp[i+1] >;                       // x_i
x_neg := func< i | xn[i+2] >;                       // x_{-i}

// R_{2m}(t,z)
R := func< m | Resultant(x_pos(m) - x_neg(m), x_pos(m+1) - x_neg(m-1), y) >;
R4 := R(2);
R8 := R(4);

// Monic in z, of degrees 16 and 256
assert Degree(R4, z) eq 16  and LeadingCoefficient(R4, z) eq 1;
assert Degree(R8, z) eq 256 and LeadingCoefficient(R8, z) eq 1;

// Squarefree at t = 2
U<zz> := PolynomialRing(Q);
at2 := hom< St -> U | [2, zz, 0] >;
assert Degree(Gcd(at2(R4), Derivative(at2(R4)))) eq 0;
assert Degree(Gcd(at2(R8), Derivative(at2(R8)))) eq 0;
