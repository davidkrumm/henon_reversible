// Proposition 4.6: the rational points on the genus-3 curve
//     X_II : y^2 = x^8 - 4x^6 - 8x^5 + 64x^3 - 128x + 64.
// Uses the Coleman integration code of Balakrishnan and Tuitman
// (https://github.com/jtuitman/Coleman); coleman.m is assumed to be loaded.

Qx<x> := PolynomialRing(Rationals());
Qxy<y> := PolynomialRing(Qx);
f := x^8 - 4*x^6 - 8*x^5 + 64*x^3 - 128*x + 64;
XII := HyperellipticCurve(f);


// Step 1. A 2-descent shows that the Jacobian has rank at most 2
assert RankBound(Jacobian(XII)) eq 2;

// Step 2. 5 is a prime of good reduction, and X_II(F_5) has 10 points, so
// X_II(Q_5) is the union of 10 residue disks
p := 5;
XIIp := ChangeRing(XII, GF(p));
assert IsNonsingular(XIIp);
assert #Points(XIIp) eq 10;

// Step 3. Coleman data at p = 5
N := 15;                                  // working p-adic precision
data := coleman_data(y^2 - f, p, N);

// Step 4. The ten known points: infinity^{+-}, (0,+-8), (+-2,+-8), (-4,+-232).
// They lie in ten different residue disks, so there is one in each disk
Qpts := Q_points(data, 1000);
assert #Qpts eq 10;
assert forall{ <i,j> : i, j in [1..#Qpts] |
               i eq j or not lie_in_same_disk(Qpts[i], Qpts[j], data) };

// Step 5. Chabauty-Coleman. Here v is a basis of the space of regular
// differentials whose integrals between the known points all vanish, and L is
// the list of common zeros in X_II(Q_5) of the integrals of the elements of v
L, v := effective_chabauty(data : Qpoints := Qpts, e := 40);

// The space spanned by v has dimension 1 = 3 - 2, so the known points generate a
// subgroup of rank at least 2. By Step 1 the rank is exactly 2, so v spans the
// space of differentials that annihilate J(Q), and L contains X_II(Q)
assert #v eq 1;

// Step 6. L has ten elements, one in the disk of each known point. As each disk
// contains a known rational point, which is itself a zero, L consists of exactly
// the known points. Hence X_II(Q) = {the ten points above}
assert #L eq 10;
assert forall{ R : R in Qpts |
               #[ S : S in L | lie_in_same_disk(R, S, data) ] eq 1 };