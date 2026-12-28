# Main theorems in complex geometry

This guide selects results from the [library](README.md). All manifolds here are finite-dimensional, complex and Hausdorff. A curve is smooth unless it is described as a divisor. The linked Lean declarations are in the `ComplexGeometry` namespace.

## Relatively minimal elliptic surfaces

### Canonical bundle formula for relatively minimal compact elliptic surfaces

Let $p:X\to B$ be a holomorphic map from a compact connected Hausdorff complex surface to a compact connected nontrivial Hausdorff complex curve. Suppose one regular fibre is connected of genus one and no fibre contains an exceptional curve of the first kind. Write $R=R^1p_*\mathcal O_X$ and write the multiple fibres as $m_iF_i$, where $m_i$ is the greatest common divisor of the component multiplicities. Then $R$ is a line bundle and

$$
K_X\simeq p^*(K_B\otimes R^\vee)\otimes
\mathcal O_X\left(\sum_i(m_i-1)F_i\right),
\qquad \deg R=-\chi(\mathcal O_X).
$$

[`LineCocycle.exists_elliptic_dual_formula`](ComplexGeometry/Surfaces/EllipticDualFormula.lean) also computes the direct images of all nonnegative powers of the canonical bundle and the dimensions of their spaces of global sections. See Barth, Hulek, Peters and Van de Ven, *Compact Complex Surfaces*, second edition, Chapter V, Theorem 12.1 and Proposition 12.2. The [twelfth-power tests](ComplexGeometry/Surfaces/EllipticTwelfthPower.lean) over a genus-zero base assume $\chi(\mathcal O_X)\ge 0$.

The [residue pairing](ComplexGeometry/Surfaces/EllipticImageDuality.lean) identifies $p_*K_X$ with $K_B\otimes R^\vee$. The proof then computes the contribution of each multiple fibre to the evaluation map.

### Kodaira dimension of a relatively minimal elliptic surface

For the same map, let $g$ be the genus of the base and put

$$
d=2g-2+\chi(\mathcal O_X)+\sum_i(1-1/m_i).
$$

Then $\kappa(X)=1$ exactly when $d>0$, and $\kappa(X)=0$ exactly when $K_X$ is torsion. Neither criterion assumes a sign for $\chi(\mathcal O_X)$.

See [`ellipticDegree_eq_sum`](ComplexGeometry/Surfaces/EllipticDegree.lean) and the [two Kodaira dimension criteria](ComplexGeometry/Surfaces/EllipticKodairaCriteria.lean).

## Minimal models of compact complex surfaces

### Existence by contraction of exceptional curves

Every compact complex surface admits a finite sequence of point blowdowns to a minimal surface. Each step lowers the second Betti number by one. The composite preserves the first Betti number, the canonical ring and all plurigenera.

See [`exists_minimalModel`](ComplexGeometry/Surfaces/MinimalReduction.lean).

### Uniqueness for connected surfaces of nonnegative Kodaira dimension

Let $X$ be compact and connected with $\kappa(X)\ge 0$. Given two such reductions $p:X\to Y$ and $q:X\to Z$, there is a unique biholomorphism $u:Y\to Z$ with $u\circ p=q$.

See [`MinimalModel.existsUnique_equiv`](ComplexGeometry/Surfaces/MinimalUniqueness.lean).

## Effective divisors on compact complex surfaces

### Local intersection formula for divisors with finite intersection

If $D$ and $E$ have finitely many common points, then

$$
D\cdot E=\sum_{x\in D\cap E}\dim_{\mathbb C}\bigl(\mathcal O_{X,x}/(f_x,g_x)\bigr),
$$

where $f_x$ and $g_x$ are local equations with their multiplicities. The left side is a cohomological pairing. The formula allows tangencies and singularities.

See [`LineCocycle.intersectionNumber_eq_sum_localIntersection`](ComplexGeometry/LineBundle/ProperIntersection.lean).

### Arithmetic adjunction for singular and nonreduced divisors

Every effective divisor $D$ satisfies

$$
2p_a(D)-2=D\cdot(D+K_X).
$$

The proof uses point blowups to [resolve the support of the strict transform](ComplexGeometry/Surfaces/DivisorResolution.lean) and descends the formula while keeping track of multiplicities.

See [`LineCocycle.arithmeticGenus_adjunction`](ComplexGeometry/LineBundle/ArithmeticAdjunction.lean).

## Line bundles on compact Riemann surfaces

Let $C$ be a compact connected Riemann surface of genus $g$ and $L$ a holomorphic line bundle on $C$.

### Riemann–Roch for line bundles on compact Riemann surfaces

$$
\dim H^0(C,L)-\dim H^1(C,L)=\deg L+1-g.
$$

The degree is defined using divisors. See [`LineCocycle.riemannRoch`](ComplexGeometry/LineBundle/RiemannRoch.lean).

### Serre duality for line bundles on compact Riemann surfaces

The residue pairing gives a complex linear isomorphism

$$
H^0(C,K_C\otimes L^\vee)\simeq H^1(C,L)^\vee.
$$

The Lean statement uses maps from $L$ to $K_C$ on the left. See [`LineCocycle.serreDuality`](ComplexGeometry/LineBundle/CurveSerreDuality.lean) and [naturality of the pairing](ComplexGeometry/LineBundle/CurveSerreNaturality.lean).

## Analytic sets and coherent sheaves on complex manifolds

### Remmert's theorem for maps proper on an analytic subset

Let $f:X\to Y$ be holomorphic between complex manifolds and $S\subseteq X$ analytic. If the restriction to $S$ is proper, then $f(S)$ is analytic in $Y$.

See [`IsAnalyticSubset.image_of_properOn`](ComplexGeometry/Manifold/Remmert.lean).

### Grauert's direct image theorem for proper maps of complex manifolds

For a proper holomorphic map $f:X\to Y$ of complex manifolds and a coherent sheaf $\mathcal F$ on $X$, the sheaf $R^q f_*\mathcal F$ is coherent for every $q\ge 0$.

See [`IsCoherent.higherDirectImage`](ComplexGeometry/Sheaf/Grauert.lean).

### Cartan–Serre finiteness for coherent sheaves on compact complex manifolds

If $X$ is compact and $\mathcal F$ is coherent, then $H^q(X,\mathcal F)$ is finite-dimensional over $\mathbb C$ for every $q\ge 0$.

See [`IsCoherent.finiteDimensional_cohomology`](ComplexGeometry/Sheaf/CartanSerre.lean).

## Holomorphic elliptic bundles over elliptic curves

For a holomorphic fibre bundle with elliptic base and elliptic fibre, the first Betti number is 2, 3 or 4. These cases give a bi-elliptic surface, a primary Kodaira surface or a complex torus, respectively. This classification requires the bundle structure. The existence of one smooth elliptic fibre alone does not supply it.

See [`HasEllipticBundle.classification`](ComplexGeometry/Surfaces/EllipticTorus.lean).
