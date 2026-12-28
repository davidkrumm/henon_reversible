// Proposition 4.9(d): the rational points on the genus-8 curve W : y^2 = f(x),
// where f is the polynomial of degree 17 defined below.
// Uses the Coleman integration code of Balakrishnan and Tuitman
// (https://github.com/jtuitman/Coleman); coleman.m is assumed to be loaded.

Qx<x> := PolynomialRing(Rationals());
Qxy<y> := PolynomialRing(Qx);
f := -x^17 - 24*x^16 - 56*x^15 + 104*x^14 + 420*x^13 + 76*x^12 - 880*x^11
     - 772*x^10 + 154*x^9 + 384*x^8 + 712*x^7 + 896*x^6 - 124*x^5 + 332*x^4
     - 224*x^3 + 28*x^2 - x;
W := HyperellipticCurve(f);
assert Genus(W) eq 8;

// Step 1. A 2-descent shows that the Jacobian has rank at most 2
assert RankBound(Jacobian(W)) eq 2;

// Step 2. 3 is a prime of good reduction, and W(F_3) has 6 points, so
// W(Q_3) is the union of 6 residue disks
p := 3;
Wp := ChangeRing(W, GF(p));
assert IsNonsingular(Wp);
assert #Points(Wp) eq 6;

// Step 3. Coleman data at p = 3
N := 20;                                  // working p-adic precision
data := coleman_data(y^2 - f, p, N);

// Step 4. The six known points: infinity, (0,0), (1,+-32), (-1,+-32).
// They lie in six different residue disks, so there is one in each disk
Qpts := Q_points(data, 1000);
assert #Qpts eq 6;
assert forall{ <i,j> : i, j in [1..#Qpts] |
               i eq j or not lie_in_same_disk(Qpts[i], Qpts[j], data) };

// Step 5. Chabauty-Coleman. Here v is a basis of the space of regular
// differentials whose integrals between the known points all vanish, and L is
// the list of common zeros in W(Q_3) of the integrals of the elements of v
L, v := effective_chabauty(data : Qpoints := Qpts, e := 50);

// The space spanned by v has dimension 6 = 8 - 2, so the known points generate a
// subgroup of rank at least 2. By Step 1 the rank is exactly 2, so v spans the
// space of differentials that annihilate J(Q), and L contains W(Q)
assert #v eq 6;

// Step 6. L has six elements, one in the disk of each known point. As each disk
// contains a known rational point, which is itself a zero, L consists of exactly
// the known points. Hence W(Q) = {the six points above}
assert #L eq 6;
assert forall{ R : R in Qpts |
               #[ S : S in L | lie_in_same_disk(R, S, data) ] eq 1 };