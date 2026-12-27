# Rational periodic points of reversible quadratic Hénon maps

Magma code for the computations in the article

> David Krumm, *Rational periodic points of reversible quadratic Hénon maps*.

The article studies rational periodic points of the quadratic Hénon maps

    H_{δ,t}(x, y) = (y, -δx + y² + t),   δ = ±1,  t ∈ Q,

which are exactly the quadratic Hénon maps over Q that are reversible. Each file
below carries out the computations for one result of the article.

## Requirements

- [Magma](http://magma.maths.usyd.edu.au/magma/).
- For the two Chabauty–Coleman computations (`genus3_chabauty.m`,
  `genus8_chabauty.m`): the Magma implementation of explicit Coleman integration
  by Balakrishnan and Tuitman, available at
  <https://github.com/jtuitman/Coleman>.

## Files

### Jacobian −1

| File | Content |
|------|---------|
| `period5.m` | Constructs Y₁(5) by saturation, computes the curve C = C₅ of orbit sums, the birational map to the genus-2 curve X, determines X(Q) by 2-descent and `Chabauty0`, and checks that the fibers over the affine points of X(Q) are empty. |

### Jacobian +1

| File | Content |
|------|---------|
| `table2_search.m` | The search for rational cycles of H_{1,t} which produced the examples in Table 2. |
| `period8_count.m` | Lemma 4.7 on the number of 8-cycles: the resultants R₈(2, z) and R₄(2, z). |
| `period8_type1.m` | Type I 8-cycles: constructs the curve D_I and a birational map to the modular curve X₁(16). |
| `period8_type2.m` | Type II 8-cycles: constructs D_II, its involution τ, the quotient D_II⁺ and a birational map to the genus-3 curve X_II. |
| `genus3_chabauty.m` | Chabauty–Coleman computation (p = 5) determining X_II(Q). |
| `period8_nonsym.m` | Non-symmetric 8-cycles: computes the curve Z ⊂ A³ and a birational map to the genus-8 curve W. |
| `genus8_chabauty.m` | Chabauty–Coleman computation (p = 3) determining W(Q). |
| `period8_galois_invariant.m` | The family of Galois-invariant 8-cycles of type I. |
