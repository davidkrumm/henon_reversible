// Lemma 4.7(a): for all but finitely many t_0, H_{1,t_0} has
// exactly 30 cycles of length 8: 6 of type I, 12 of type II, 12 non-symmetric.

Q := Rationals();

// x_i (0 <= i <= 5) and x_{-i} (0 <= i <= 4) over Q[t], with x = z - 2y
St<t,z,y> := PolynomialRing(Q, 3);
xp := [z - 2*y, y];                                 // x_0, x_1, ..., x_5
for i in [3..6] do Append(~xp, -xp[i-2] + xp[i-1]^2 + t); end for;
xn := [y, z - 2*y];                                 // x_1, x_0, x_{-1}, ..., x_{-4}
for i in [3..6] do Append(~xn, -xn[i-2] + xn[i-1]^2 + t); end for;
x_pos := func< i | xp[i+1] >;                       // x_i
x_neg := func< i | xn[i+2] >;                       // x_{-i}

// For m = 2, 4: x_{m+1} - x_{1-m} is monic in y of degree 2^m
for m in [2, 4] do
    q := x_pos(m+1) - x_neg(m-1);
    assert Degree(q, y) eq 2^m and LeadingCoefficient(q, y) eq 1;
end for;

// Specialize to t = 2, then take resultants in y
S<zs,ys> := PolynomialRing(Q, 2);
spec := hom< St -> S | [2, zs, ys] >;
U<zz> := PolynomialRing(Q);
toU := hom< S -> U | [zz, 0] >;
R := func< m | toU(Resultant(spec(x_pos(m) - x_neg(m)),
                             spec(x_pos(m+1) - x_neg(m-1)), ys)) >;
R8 := R(4);
R4 := R(2);
assert Degree(R8) eq 256 and Degree(Gcd(R8, Derivative(R8))) eq 0;
assert Degree(R4) eq 16  and Degree(Gcd(R4, Derivative(R4))) eq 0;