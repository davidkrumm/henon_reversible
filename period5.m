Q := Rationals();

// Construct curve Y_1(5)

R<t,x,y> := PolynomialRing(Q, 3);
x0 := x; x1 := y;
x2 := x0 + x1^2 + t;
x3 := x1 + x2^2 + t;
x4 := x2 + x3^2 + t;
x5 := x3 + x4^2 + t;
x6 := x4 + x5^2 + t;
I := ideal< R | x5 - x, x6 - y >;
J := ideal< R | x1 - x, x2 - y >;
S := Saturation(I, J);
Y1_5 := Scheme(AffineSpace(R), S);

// Construct curve C

A2<T,U> := AffineSpace(Q, 2);
rho := map< Y1_5 -> A2 | [t, x0 + x1 + x2 + x3 + x4] >;
C := Curve(Image(rho));
F := DefiningPolynomial(C);
F := F / MonomialCoefficient(F, U^6);
assert F eq U^6 + 11*T*U^4 + 24*U^4 + 19*T^2*U^2 + 96*T*U^2 + 180*U^2 
+ 9*T^3 + 72*T^2 + 180*T + 360;

// Construct birational map psi : C -> X

P<z> := PolynomialRing(Q);
X := HyperellipticCurve(z^5 + 2*z^4 - z^3 + z^2 + 3*z - 6);
w := U^2 + T;
psi := map< C -> X | [w/2 + 1, w*(w+6)*U/6, 1] >;
assert IsInvertible(psi);

// Determine rational points on X

Jac := Jacobian(X);
assert RankBound(Jac) eq 0;
Xpts := Chabauty0(Jac); Xpts;

// Show fibers of psi over (-2,0) and (1,0) are empty

assert Evaluate(F,[-U^2 - 6, U]) eq -72;
assert Evaluate(F,[-U^2, U]) eq 360;
