# Main theorems in complex geometry

This guide selects results from the [library](README.md). Unless otherwise specified, manifolds are finite-dimensional, complex and Hausdorff. Unless otherwise specified, a curve is smooth. The linked Lean declarations are in the `ComplexGeometry` namespace.

- **Surfaces** · [Enriques–Kodaira classification](#ten-classes-of-compact-complex-surfaces) · [Hopf surfaces](#hopf-surfaces) · [Minimal models](#minimal-models-of-compact-complex-surfaces) · [Plurigenera](#growth-of-plurigenera-on-compact-complex-manifolds) · [Euler numbers](#euler-numbers-of-compact-complex-surfaces)
- **Elliptic surfaces** · [Algebraic dimension one](#compact-complex-surfaces-of-algebraic-dimension-one) · [Kodaira fibers](#kodaira-fiber-types) · [Canonical bundle formula](#canonical-bundle-formula-for-relatively-minimal-compact-elliptic-surfaces) · [Elliptic bundles](#holomorphic-elliptic-bundles-over-elliptic-curves)
- **Curves and divisors** · [Riemann–Roch and residue duality](#line-bundles-on-compact-riemann-surfaces) · [Smooth hypersurfaces](#smooth-hypersurfaces-and-their-divisor-lines) · [Intersections and adjunction](#effective-divisors-on-compact-complex-surfaces)
- **Complex manifolds** · [Proper maps and coherent sheaves](#analytic-sets-and-coherent-sheaves-on-complex-manifolds) · [Dolbeault cohomology](#harmonic-representatives-and-the-dolbeault-index) · [De Rham cohomology](#de-rham-cohomology-and-periods) · [Smooth forms of type (p,q)](#smooth-forms-of-type-pq) · [Hermitian metrics and the decomposition of forms](#hermitian-metrics-and-the-decomposition-of-forms) · [Kähler identities](#kähler-identities) · [Hodge decomposition](#hodge-decomposition) · [Del-delbar lemma](#the-del-delbar-lemma) · [Hard Lefschetz theorem](#the-hard-lefschetz-theorem) · [Lefschetz theorem on (1,1)-classes](#the-lefschetz-theorem-on-11-classes) · [Hodge index theorem](#the-hodge-index-theorem) · [Kodaira and Nakano vanishing](#kodaira-and-nakano-vanishing) · [Serre duality](#serre-duality-on-compact-complex-manifolds) · [Hirzebruch–Riemann–Roch and Noether’s formula](#hirzebruchriemannroch-and-noethers-formula) · [Chern forms of a connection](#chern-forms-of-a-connection)

## Ten classes of compact complex surfaces

Every compact connected complex surface $X$ admits a [minimal model](#minimal-models-of-compact-complex-surfaces). The Enriques–Kodaira classification assigns exactly one of the following ten classes to all minimal models of $X$. See [`enriques_kodaira_classification`](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) for the combined theorem, corresponding to Barth, Hulek, Peters and Van de Ven, *Compact Complex Surfaces*, second edition, VI.1.1 and Table 10.

The [numerical tests](ComplexGeometry/Surface/Classification/Table/Numbers.lean) use $X$ itself. Write $\kappa$ for its Kodaira dimension, $b_1$ for its first Betti number and $d$ for the least **positive** integer $m$ with $H^0(X,K_X^{\otimes m})\ne 0$. Set $d=0$ if there is no such integer. Only the Enriques and K3 rows need $d$.

| Class of the minimal model | $\kappa$ | Further conditions on $X$ |
|---|---|---|
| Rational | $-\infty$ | $b_1=0$ |
| Class VII | $-\infty$ | $b_1=1$ |
| Ruled over a curve of positive genus | $-\infty$ | $b_1\gt 1$ |
| Enriques | $0$ | $b_1=0$, $d=2$ |
| Bi-elliptic | $0$ | $b_1=2$ |
| Kodaira | $0$ | $b_1=3$ (primary) or $b_1=1$ (secondary) |
| K3 | $0$ | $b_1=0$, $d=1$ |
| Complex torus | $0$ | $b_1=4$ |
| Properly elliptic | $1$ | None |
| General type | $2$ | None |

For any minimal model $M$, [`MinimalModel.hasClass_iff_matches`](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) equates [membership](ComplexGeometry/Surface/Classification/Table/Membership.lean) with the conditions in the table. The [two Kodaira types](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) share a row. To distinguish them when $\kappa(X)=0$, use `M.isPrimaryKodairaSurface_iff` for $b_1(X)=3$ and `M.isSecondaryKodairaSurface_iff` for $b_1(X)=1$. See the [examples using the invariants of the original surface](FirstSteps.md#identify-a-kodaira-surface). The table omits the other numerical columns of Table 10.

[Rationality](ComplexGeometry/Surface/Classification/Table/Negative.lean) is witnessed by a common smooth modification of the model and the projective plane. For a holomorphic $\mathbb P^1$-bundle over a compact connected curve, the total space is rational exactly when the base has genus zero. For a [sphere bundle](ComplexGeometry/Surface/Ruled/Rational/RationalRuling.lean) `h` with compact connected Hausdorff total space, `h.isRationalSurface_of_genus_zero hg` takes a proof `hg` that the base has genus zero. The proof derives the dimension of the model and the Hausdorff property of the base from the bundle, then uses the algebraic dimension and Serre duality. See the [application to a ruling](FirstSteps.md#recognize-a-rational-ruled-surface). The ruled row requires positive base genus. The [transition maps](ComplexGeometry/Curve/Sphere/Automorphism/Transition.lean) locally have holomorphic fractional linear representatives.

The proof treats algebraic dimensions [zero](ComplexGeometry/Surface/AlgebraicDimension/Zero/Classification.lean), [one](#compact-complex-surfaces-of-algebraic-dimension-one) and [two](ComplexGeometry/Surface/AlgebraicDimension/Two/KodairaDimension.lean) separately. In algebraic dimension zero the minimal model is of class VII, a K3 surface or a complex torus.

The [product of two Riemann spheres](FirstSteps.md#the-riemann-sphere-and-its-square) illustrates how to use the classification. Projecting to the second factor gives a sphere bundle over a genus-zero curve. The Kodaira dimension and first Betti number identify the rational row.

## Hopf surfaces

Let $X$ be a compact connected complex surface of [class VII](ComplexGeometry/Surface/Classification/Basic.lean), so $\kappa(X)=-\infty$ and $b_1(X)=1$. If $b_2(X)=0$ and $X$ contains a compact analytic curve, then $X$ is a Hopf surface.

[`IsClassVII.hasPuncturedCover_of_curve`](ComplexGeometry/Surface/AlgebraicDimension/ClassVIICurveCover.lean) takes any nonempty [analytic hypersurface](ComplexGeometry/AnalyticSet/Hypersurface/Basic.lean). It may be singular or reducible. The class VII hypothesis supplies the surface dimension, compactness, connectedness and Hausdorff property. The conclusion [`HasPuncturedCover`](ComplexGeometry/Manifold/PuncturedSpace/PuncturedProjection.lean) gives a surjective, locally biholomorphic covering map from $\mathbb C^2\setminus\lbrace 0\rbrace$ to $X$.

Algebraic dimension two would give a line bundle with positive self-intersection, impossible when $b_2=0$. In [algebraic dimension one](ComplexGeometry/Surface/AlgebraicDimension/One/ClassVIIPunctured.lean), the proof uses the elliptic fibration and its multiple fibers. In algebraic dimension zero, [two distinct irreducible curves](ComplexGeometry/Surface/AlgebraicDimension/Zero/TwoCurveCover.lean) give local equations for both coordinates of the covering construction. With [only one irreducible curve](ComplexGeometry/Surface/AlgebraicDimension/Zero/OneCurveCover.lean), the proof obtains the second coordinate by solving a Čech coboundary equation.

## Euler numbers of compact complex surfaces

Let $e(X)$ denote the [topological Euler characteristic](ComplexGeometry/Topology/Betti/Euler.lean) `topologicalEulerChar X` and $\chi(\mathcal F)$ the holomorphic Euler characteristic of a coherent sheaf. For a compact connected Hausdorff complex surface $X$, a [minimal model](ComplexGeometry/Surface/Classification/Table/EulerCharacteristic.lean) $X\to Y$ obtained by $r$ point contractions satisfies $e(X)=e(Y)+r$. Use `M.eulerChar_eq` directly with `topologicalEulerChar`. The equality `M.canonicalSquare_add_eulerChar` states that $K^2+e$ is unchanged by these contractions. In the core package, [`M.noether_eq_iff`](ComplexGeometry/Surface/MinimalModel/NoetherTransfer.lean) transfers Noether's identity in either direction. The [optional package](#hirzebruchriemannroch-and-noethers-formula) proves the identity itself.

The [surface formula](ComplexGeometry/Fibration/SurfaceFiber/SurfaceBetti.lean) `surface_eulerChar d` gives $e(X)=2-2b_1(X)+b_2(X)$ for a compact connected Hausdorff complex surface of dimension two. In class VII, `h.eulerChar_eq_secondBetti` gives $e(X)=b_2(X)$ since $b_1(X)=1$. Use [`h.eulerChar_eq_zero_iff`](ComplexGeometry/Surface/Classification/Table/EulerBetti.lean) to pass directly between $e(X)=0$ and $b_2(X)=0$. See [how to count contractions](FirstSteps.md#count-point-contractions).

For a [finite unramified covering](ComplexGeometry/Surface/Cover/CharacteristicNumbers.lean) $p:X\to Y$ of compact Hausdorff complex manifolds with constant positive degree $n$, `eulerChar_of_localDiffeomorph` gives $e(X)=n e(Y)$ in every dimension. For biholomorphic surfaces, `noether_eq_iff_of_diffeomorph` transfers Noether's identity. The theorem only needs the existence of a biholomorphism. Given a specific map `φ`, supply `⟨φ⟩`. For a finite unramified covering of surfaces with connected target, `noether_eq_iff_of_localDiffeomorph` also requires $\chi(\mathcal O_X)=n\chi(\mathcal O_Y)$.

The following bounds and vanishing criteria hold for compact connected Hausdorff complex surfaces.

- In [general type](ComplexGeometry/Surface/Fibration/Period/GeneralType.lean), $e(X)\gt r$, including when $X$ is nonminimal.
- For a [relatively minimal elliptic fibration](ComplexGeometry/Surface/Classification/Table/EllipticEuler.lean) on $X$, $e(X)\ge 0$. It vanishes exactly when $\chi(\mathcal O_X)=0$, equivalently when every fiber has smooth support. Multiple fibers are allowed.
- For $\kappa(X)\le 0$, [simultaneous vanishing](ComplexGeometry/Surface/Classification/Table/ZeroEuler.lean) of $e(X)$ and the rational first Chern class of $K_X$ characterizes complex tori, bi-elliptic surfaces, Kodaira surfaces and class VII surfaces with $b_2=0$.

On any compact complex surface the [holomorphic de Rham sequence](ComplexGeometry/Sheaf/HolomorphicDeRham/Euler.lean) gives

$$
e(X)=\chi(\mathcal O_X)-\chi(\Omega_X^1)+\chi(K_X).
$$

The [cotangent sheaf](ComplexGeometry/Sheaf/HolomorphicDeRham/Coherence.lean) is coherent in every dimension. For K3 and Enriques surfaces the [core comparison](ComplexGeometry/Surface/Classification/Table/BettiEuler.lean) relates the Euler characteristic to the second Betti number. The [optional package](#hirzebruchriemannroch-and-noethers-formula) computes both using Noether's formula.

## Compact complex surfaces of algebraic dimension one

For a complex manifold $X$, [`algebraicDimension`](ComplexGeometry/Manifold/Meromorphic/AlgebraicDimension.lean) is the transcendence degree over $\mathbb C$ of the algebra of meromorphic functions. On a connected manifold this algebra is a field, and `algebraicDimension_eq_zero_iff` characterizes dimension zero by the constancy of all meromorphic functions. For compact Hausdorff $X$, [`algebraicDimension_le_finrank`](ComplexGeometry/LineBundle/Growth/MeromorphicBound.lean) bounds the algebraic dimension by the complex dimension, even when $X$ is disconnected.

Now let $X$ be a compact connected complex surface with $a(X)=1$.

### Existence and descent of the elliptic fibration

There is a proper holomorphic surjection $p:X\to B$ onto a compact connected Riemann surface, with connected fibers and regular fibers of genus one. The construction works on the original surface, without assuming minimality or the existence of a section. See [`isEllipticSurface_of_algebraicDimension_one`](ComplexGeometry/Surface/AlgebraicDimension/One/Fibration.lean) and Barth, Hulek, Peters and Van de Ven, *Compact Complex Surfaces*, second edition, Chapter VI, Proposition 5.1.

For every [minimal model](ComplexGeometry/Surface/AlgebraicDimension/One/Descent.lean) $\pi:X\to Y$, one has $a(Y)=1$. There is a unique relatively minimal elliptic fibration $q:Y\to B$ with $q\circ\pi=p$. If $\pi$ contracts $r$ curves in successive point blowdowns, then the [canonical self-intersections](ComplexGeometry/Surface/AlgebraicDimension/One/CanonicalSquare.lean) satisfy $K_Y^2=0$ and $K_X^2=-r$.

### Classification of the minimal model

The [six alternatives](ComplexGeometry/Surface/AlgebraicDimension/One/MinimalModels.lean) concern $Y$. The [recognition theorem](ComplexGeometry/Surface/AlgebraicDimension/One/ModelClassification.lean) distinguishes them using the Kodaira dimension $\kappa(X)$ and first Betti number $b_1(X)$ of the original surface.

| Invariants of $X$ | Type of $Y$ |
|---|---|
| $\kappa(X)=1$ | Properly elliptic |
| $\kappa(X)=-\infty$ | Class VII |
| $\kappa(X)=0$, $b_1(X)=0$ | K3 |
| $\kappa(X)=0$, $b_1(X)=1$ | Secondary Kodaira |
| $\kappa(X)=0$, $b_1(X)=3$ | Primary Kodaira |
| $\kappa(X)=0$, $b_1(X)=4$ | Complex torus |

For a minimal $X$, see [`IsMinimalSurface.recognition_of_algebraicDimension_one`](ComplexGeometry/Surface/AlgebraicDimension/One/Recognition.lean). In algebraic dimension one, a class VII surface with $b_2=0$ [is a Hopf surface](ComplexGeometry/Surface/AlgebraicDimension/One/ClassVIIPunctured.lean).

## Growth of plurigenera on compact complex manifolds

Write $P_m(X)=\dim_{\mathbb C}H^0(X,K_X^{\otimes m})$. For a compact connected complex manifold $X$ and any integer $k\geq 0$, the bound $\kappa(X)\leq k$ is [equivalent](ComplexGeometry/Manifold/Canonical/Growth/TaylorBound.lean) to the existence of $C\gt 0$ with $P_m(X)\leq C(m+1)^k$ for all $m\geq 0$. Ratios of sections of the same degree give [the inequality](ComplexGeometry/Manifold/Canonical/Growth/Comparison.lean) $\kappa(X)\leq a(X)$.

For a compact connected complex surface and $k=1$ or $2$, $\kappa(X)=k$ holds exactly when there are constants $a,b\gt 0$ such that

$$
a m^k \lt P_m(X) \lt b m^k
$$

for **every sufficiently large** $m$. The linear and quadratic cases characterize [properly elliptic surfaces](ComplexGeometry/Surface/Classification/PolynomialGrowth.lean) and [surfaces of general type](ComplexGeometry/Surface/Classification/PositiveDimension.lean), respectively.

## Regular surface fibers

Suppose $p:M\to B$ is a holomorphic map from a compact Hausdorff complex threefold with $b_2(M)=0$ to a complex curve with closed points. At a regular value $b$, [`regularFiber_surface_invariants`](ComplexGeometry/Fibration/SurfaceFiber/SurfaceFiberNumbers.lean) gives minimality of the fiber, vanishing of the rational first Chern class of its canonical line and of the Euler class of its tangent bundle, and zero topological Euler characteristic. Use `regularSurfaceFiberAtlas hD hF hp b hy` with proofs that the ambient model has dimension three and the fiber model has dimension two. The [comparison with an arbitrary splitting](ComplexGeometry/Fibration/RegularFiber/Basic.lean) gives the same atlas for the same models. The regularity condition holds even for $b$ outside the image of $p$, when the fiber is empty.

For the Euler characteristic alone, use `regularFiber_topologicalEulerChar_eq_zero hd hp b hy hb`. Here `hd` gives the complex dimension of $M$ as $r+2$ for any natural number $r$, `hp` gives holomorphicity, `hy` gives surjectivity of the derivative along the fiber, and `hb` gives $b_2(M)=0$. No model splitting or proof of finite CW type is needed.

## Relatively minimal elliptic surfaces

### Kodaira fiber types

Let $p:X\to B$ be a [relatively minimal](ComplexGeometry/Surface/MinimalModel/RelativeMinimality.lean) [elliptic fibration](ComplexGeometry/Surface/Elliptic/Basic.lean) from a compact connected Hausdorff complex surface to a Hausdorff complex curve. Each fiber divisor has a unique [Kodaira type](ComplexGeometry/Surface/Elliptic/FiberType.lean) and a positive multiplicity $m$, the greatest common divisor of its component multiplicities. A section of $p$ is not required.

[`IsEllipticFibration.kodaira_fiber_classification`](ComplexGeometry/Surface/Elliptic/FiberClassification.lean) describes the reduced support, its singularities and the primitive component weights. Each component has multiplicity $m$ times its primitive weight. For example, two components can meet in two transverse points (type $I_2$) or be tangent at a single point (type $III$). If $m\gt 1$, the type is $I_n$ for some $n\ge 0$, including $I_0$ for a smooth elliptic support.

For an elliptic fibration `f`, use `f.fiberMultiplicity b` for $m$ and `f.fiberPrimitiveWeight b i` for the primitive weight of component $i$. The formulas `f.fiberMultiplicity_pos b` and `f.fiberWeight_eq_mul_primitiveWeight b i` give positivity and the component weight formula on a preconnected total space, even without compactness or relative minimality. The [multiple fiber example](FirstSteps.md#recognize-a-multiple-fiber) derives the type restriction without choosing an enumeration of the components.

### Canonical bundle formula for relatively minimal compact elliptic surfaces

Let $p:X\to B$ be a holomorphic map from a compact connected Hausdorff complex surface to a compact connected nontrivial Hausdorff complex curve. Suppose one regular fiber is connected of genus one and no fiber contains an exceptional curve of the first kind. Write $R=R^1p_*\mathcal O_X$ and write the multiple fibers as $m_iF_i$, where $m_i$ is the greatest common divisor of the component multiplicities. Then $R$ is a line bundle and

$$
K_X\simeq p^*(K_B\otimes R^\vee)\otimes
\mathcal O_X\left(\sum_i(m_i-1)F_i\right),
\qquad \deg R=-\chi(\mathcal O_X).
$$

Given an elliptic fibration `f` and relative minimality `hm`, [`f.exists_elliptic_dual_formula hm`](ComplexGeometry/Surface/Elliptic/Canonical/FibrationFormula.lean) also computes the direct images of all nonnegative powers of the canonical bundle and the dimensions of their spaces of global sections. The line $K_B\otimes R^\vee$ is `R.homCanonical`. The theorem chooses a regular fiber in the proof. If you start with a specific connected regular fiber of genus one, use [`LineCocycle.exists_elliptic_dual_formula`](ComplexGeometry/Surface/Elliptic/Canonical/BundleFormula.lean) with the dimension of the surface and the data of that fiber.

See Barth, Hulek, Peters and Van de Ven, *Compact Complex Surfaces*, second edition, Chapter V, Theorem 12.1 and Proposition 12.2.

The [residue pairing](ComplexGeometry/Surface/Elliptic/DirectImage/ImageDuality.lean) identifies $p_*K_X$ with $K_B\otimes R^\vee$. The proof then computes the contribution of each multiple fiber to the evaluation map.

### Kodaira dimension of a relatively minimal elliptic surface

For the same map, let $g$ be the genus of the base and put

$$
d=2g-2+\chi(\mathcal O_X)+\sum_i(1-1/m_i).
$$

Then $\kappa(X)=1$ exactly when $d\gt 0$, and $\kappa(X)=0$ exactly when $K_X$ is torsion. Neither criterion assumes a sign for $\chi(\mathcal O_X)$.

See [`ellipticDegree_eq_sum`](ComplexGeometry/Surface/Elliptic/KodairaDimension/Degree.lean) and the [two Kodaira dimension criteria](ComplexGeometry/Surface/Elliptic/KodairaDimension/KodairaCriteria.lean).

When the base has genus zero, the [twelfth power of the canonical line](ComplexGeometry/Surface/Elliptic/KodairaDimension/TwelfthPower.lean) already distinguishes the three cases. For an elliptic fibration `f`, relative minimality `hm` and genus zero `hb`, use the following equivalences. Properness and surjectivity of the fibration imply that the base is Hausdorff. The proof supplies a regular fiber and the [Euler bound](ComplexGeometry/Surface/Elliptic/Discriminant/EulerBound.lean) from the fibration.

| $\kappa(X)$ | Criterion | Application |
|---|---|---|
| $-\infty$ | $P_{12}(X)=0$ | `f.kodairaDimension_eq_bot_iff_plurigenus_twelve hm hb` |
| $0$ | $K_X^{\otimes 12}$ is trivial | `f.kodairaDimension_eq_zero_iff_twelfth_power hm hb` |
| $1$ | A nonzero section of $K_X^{\otimes 12}$ vanishes somewhere | `f.kodairaDimension_eq_one_iff_twelfth_vanishing hm hb` |

For a proper holomorphic map from a connected Hausdorff complex surface to a connected Hausdorff curve, [one connected regular fiber of genus one](FirstSteps.md#recognize-an-elliptic-fibration) suffices. Given the dimension proof `d`, the atlas `regularCurveFiberAtlas d hp b hy` puts a complex curve structure on the fiber. Use [`IsEllipticFibration.of_regularFiber`](ComplexGeometry/Surface/Elliptic/RegularFiber.lean) to obtain `f`. If the surface is compact, the fibration is relatively minimal and the base has genus zero, you can then [apply the vanishing test](FirstSteps.md#test-the-twelfth-plurigenus).

### Euler characteristic and local triviality of a relatively minimal compact elliptic surface

For a relatively minimal [elliptic fibration](ComplexGeometry/Surface/Elliptic/Basic.lean) on a compact connected complex surface, the [holomorphic Euler characteristic](ComplexGeometry/Surface/Elliptic/Discriminant/EulerBound.lean) is nonnegative. It vanishes exactly when [every fiber has smooth support](ComplexGeometry/Surface/Elliptic/Discriminant/EulerSmoothSupport.lean). This allows multiple fibers.

The map is a [holomorphic fiber bundle with a fixed elliptic curve as fiber](ComplexGeometry/Surface/Elliptic/LocalProduct/BundleCriterion.lean) exactly when $\chi(\mathcal O_X)=0$ and there are no multiple fibers.

## Minimal models of compact complex surfaces

### Blowing up a point

For a point $a$ on a Hausdorff complex surface $X$, the [blow-up](ComplexGeometry/Surface/Blowup/AtPoint.lean) $\pi\colon\widetilde X\to X$ is a proper surjective holomorphic map. The fiber over $a$ is a smooth rational curve of self-intersection $-1$. Away from that fiber, $\pi$ is a biholomorphism onto $X\setminus\{a\}$. These statements hold for noncompact surfaces as well.

For two choices of linear coordinates `e` and `e'`, [`PointBlowup.coordinateEquiv e e' a`](ComplexGeometry/Surface/Blowup/CoordinateComparison.lean) is the unique biholomorphism over $X$ between the two blow-ups. It identifies the exceptional curves as subsets. The parametrization by the projective line can depend on the coordinates.

For compact $X$, the [first Betti number is unchanged and the second increases by one](ComplexGeometry/Surface/MinimalModel/Sequence/PointBlowdownBetti.lean). The [canonical square](ComplexGeometry/Surface/MinimalModel/CanonicalSquare.lean) decreases by one. The [examples](FirstSteps.md#blow-up-a-point) derive these numerical formulas from the point blowdown and show how to pass to a coordinate model.

### Existence by contraction of exceptional curves

Every compact complex surface admits a finite sequence of point blowdowns to a minimal surface. Each step lowers the second Betti number by one. The composite preserves the first Betti number, the canonical ring and all plurigenera.

See [`exists_minimalModel`](ComplexGeometry/Surface/MinimalModel/Reduction.lean).

### Uniqueness outside the rational and positive-genus ruled classes

Let $p:X\to Y$ and $q:X\to Z$ be two reductions of a compact connected complex surface. If the common class is neither rational nor ruled over a curve of positive genus, the reductions have the same length and there is a unique biholomorphism $u:Y\to Z$ with $u\circ p=q$. This includes class VII. The theorem makes no uniqueness assertion in the two exceptional classes.

See [`MinimalModel.comparison_of_hasClass`](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) or, for nonnegative Kodaira dimension, [`MinimalModel.existsUnique_equiv`](ComplexGeometry/Surface/MinimalModel/Uniqueness.lean).

## Effective divisors on compact complex surfaces

### Cup products and intersection numbers on a surface

Let $X$ be a compact Hausdorff complex surface. The intersection number of two line bundles is the pairing of their integral Euler classes. Suppose $X$ is connected. Then the first Chern classes give the same number. If closed real two-forms $\sigma$ and $\tau$ have the respective first Chern periods, then
$$
L\cdot K=\int_X \sigma\wedge\tau.
$$

Use [the comparison for line bundles](ComplexGeometry/Surface/Intersection/Pairing/LineIntersection.lean), [the period formula](ComplexGeometry/Surface/Intersection/Pairing/DeRham.lean), and [the integration formula](ComplexGeometry/Surface/Orientation/ProductPeriod.lean). The [examples](FirstSteps.md#compute-an-intersection-number) show both coefficient conversions.

### Local intersection formula for divisors with finite intersection

If $D$ and $E$ have finitely many common points, then

$$
D\cdot E=\sum_{x\in D\cap E}\dim_{\mathbb C}\bigl(\mathcal O_{X,x}/(f_x,g_x)\bigr),
$$

where $f_x$ and $g_x$ are local equations with their multiplicities. The left side is a cohomological pairing. The formula allows tangencies and singularities.

See [`LineCocycle.intersectionNumber_eq_sum_localIntersection`](ComplexGeometry/Surface/Intersection/Cycle/ProperIntersection.lean).

### Arithmetic adjunction for singular and nonreduced divisors

Every effective divisor $D$ satisfies

$$
2p_a(D)-2=D\cdot(D+K_X).
$$

The proof uses point blowups to [resolve the support of the strict transform](ComplexGeometry/Surface/Resolution/DivisorResolution.lean) and descends the formula while keeping track of multiplicities.

An [effective divisor](FirstSteps.md#describe-an-effective-divisor) can be specified by local equations or by a line bundle and a section with dense nonzero locus. Passing to local equations and back recovers the pair up to a unique isomorphism preserving the section. The formula for the arithmetic genus of $D+D'$ also covers the case $D=D'$. For a [double line in the projective plane](Tests/SurfaceExamples.lean), the equality $H^2=1$ gives $p_a(2H)=2p_a(H)$.

See [`LineCocycle.arithmeticGenus_adjunction`](ComplexGeometry/Surface/Adjunction/ArithmeticAdjunction.lean).

## Line bundles on compact Riemann surfaces

Let $C$ be a compact connected Riemann surface of genus $g$ and $L$ a holomorphic line bundle on $C$.

### Riemann–Roch for line bundles on compact Riemann surfaces

$$
\dim H^0(C,L)-\dim H^1(C,L)=\deg L+1-g.
$$

The degree is defined using divisors. See [`LineCocycle.riemannRoch`](ComplexGeometry/Curve/RiemannRoch/Basic.lean).

The [divisor construction](FirstSteps.md#from-a-divisor-on-a-curve-to-its-line-bundle) takes signed multiplicities with locally finite support. When the curve is compact, [the comparison with finite sums](ComplexGeometry/Curve/Divisor/WeilComparison.lean) preserves the coefficients, addition and degree.

### Serre duality for line bundles on compact Riemann surfaces

The residue pairing gives a complex linear isomorphism

$$
H^0(C,K_C\otimes L^\vee)\simeq H^1(C,L)^\vee.
$$

The Lean statement uses maps from $L$ to $K_C$ on the left. See [`LineCocycle.serreDuality`](ComplexGeometry/Curve/SerreDuality/Basic.lean) and [naturality of the pairing](ComplexGeometry/Curve/SerreDuality/Naturality.lean). For $L=K_C$ the identity map gives the residue trace on $H^1(C,K_C)$. Its relation to integration is stated under [Serre duality on compact complex manifolds](#serre-duality-on-compact-complex-manifolds).

## Analytic sets and coherent sheaves on complex manifolds

### Smooth hypersurfaces and their divisor lines

For a closed smooth hypersurface $D$ in a complex manifold $X$, [the divisor line and its canonical section](ComplexGeometry/Divisor/Hypersurface/Cartier.lean) give the pair $(\mathcal O_X(D),s_D)$. The section vanishes simply along $D$. There is a unique isomorphism to any other such pair carrying $s_D$ to the given section. See the [example with the Picard group](FirstSteps.md#from-a-smooth-hypersurface-to-its-divisor-line).

To start from a parametrization, use `isSmoothHypersurface_of_closedEmbedding_of_finrank` with a closed holomorphic embedding, injective differential and the codimension-one equality. To start from a section, `isSmoothHypersurface_iff_exists_definingSection_of_finrank` gives the characterization for finite-dimensional models of the specified dimensions.

On a complex surface, let $i\colon B\to X$ be a holomorphic map from a curve. The [local order of contact](ComplexGeometry/Surface/Intersection/Local/LocalIntersection.lean) at $b$ is the vanishing order of $f\circ i$ for any regular local equation $f$ of $D$ at $i(b)$. It is zero away from $D$ and infinite exactly when $i$ maps a neighborhood of $b$ into $D$. The [graph example](FirstSteps.md#compute-the-order-of-contact) computes this order from an equation of a coordinate axis by using `isSmoothHypersurface_iff_local_equations_of_finrank` and `intersectionOrder_eq`.

If $B$ is compact, Hausdorff and connected, the [intersection number](ComplexGeometry/Surface/Intersection/Curve/CurveIntersection.lean) is the degree of $i^*\mathcal O_X(D)$. Two cases are useful.

- If $i(B)\nsubseteq D$, the [finite sum formula](ComplexGeometry/Surface/Intersection/Pairing/IntersectionDivisor.lean) computes this degree by adding up the local orders over $i^{-1}(D)$.
- If $i$ embeds $B$ onto $D$, the degree is the self-intersection $D^2$. The [independence and symmetry formulas](ComplexGeometry/Surface/Intersection/Curve/CurveSymmetry.lean) use holomorphic embeddings with injective differential. A multiple cover can change the degree. For example, pulling back the divisor line of a projective line in $\mathbb P^2$ along a degree-$n$ map to that line gives degree $n$, while the line itself has self-intersection one.

In any dimension, if $i\colon Y\to X$ is a holomorphic immersion of codimension one whose image $D$ is a closed smooth hypersurface modeled on the same space as $Y$, the [normal line and adjunction isomorphisms](ComplexGeometry/Divisor/Hypersurface/Adjunction.lean) give

$$
N_i \simeq i^*\mathcal O_X(D),\qquad i^*(K_X\otimes\mathcal O_X(D))\simeq K_Y.
$$

At $y\in Y$, the differential of $s_D$ at $i(y)$ maps the ambient tangent space onto the fiber of $\mathcal O_X(D)$ with kernel $di_y(T_yY)$. The formula `normalProjection_project` evaluates this quotient map without a splitting.

For a compact connected Hausdorff curve embedded in a surface, taking degrees gives [the genus formula](ComplexGeometry/Surface/Adjunction/AdjunctionGenus.lean) $\deg(i^*K_X)+D^2=2g(D)-2$. See the [calculation for a curve of genus zero](FirstSteps.md#compute-a-self-intersection-by-adjunction).

When $Y$ is nonempty, both isomorphisms use the same choice of a linear identification of the ambient model with the product of the hypersurface model and $\mathbb C$. Their coefficients in the preferred frames multiply to one (`adjunction_mul_normalIso`). Replacing an identification $e$ by $e'$ multiplies the adjunction coefficient by $\det(e'\circ e^{-1})$ and the normal coefficient by its reciprocal. The ratios of each coefficient at two points are independent of the choice (`adjunction_mul_eq`, `normalIso_mul_eq`). When $Y$ is empty, the two maps are uniquely determined.

For the embedded case see Barth, Hulek, Peters and Van de Ven, [*Compact Complex Surfaces*](https://link.springer.com/book/10.1007/978-3-642-57739-0), second edition, Chapter I, Proposition 6.3 and Theorem 6.4 (p. 28). For intersection with a compact curve on a connected surface, see Chapter II, §10, equation (15) (p. 83).

### Remmert's theorem for maps proper on an analytic subset

Let $f:X\to Y$ be holomorphic between complex manifolds and $S\subseteq X$ analytic. If the restriction to $S$ is proper, then $f(S)$ is analytic in $Y$.

See [`IsAnalyticSubset.image_of_properOn`](ComplexGeometry/AnalyticSet/Remmert.lean).

### Grauert's direct image theorem for proper maps of complex manifolds

For a proper holomorphic map $f:X\to Y$ of complex manifolds and a coherent sheaf $\mathcal F$ on $X$, the sheaf $R^q f_*\mathcal F$ is coherent for every $q\ge 0$.

See [`IsCoherent.higherDirectImage`](ComplexGeometry/Sheaf/Coherent/Grauert.lean).

### Descent of functions and line bundle sections to a curve

Let $p\colon X \to B$ be a proper, open, surjective holomorphic map from a finite-dimensional complex manifold to a complex curve. Suppose every regular fiber is connected. For any holomorphic line bundle $L$ on $B$, pullback gives an isomorphism $L \simeq p_*p^*L$ of sheaves of modules. On each open set $U$ in $B$, a holomorphic section of $p^*L$ on $p^{-1}(U)$ descends uniquely to $U$, even across critical values.

Use [`LineCocycle.curvePullbackDirectImageIso`](ComplexGeometry/Fibration/DirectImage/CurveDirectImage.lean) for the isomorphism and the [worked example](FirstSteps.md#descend-a-section-to-a-curve) for descent on one open set. For scalar functions, [`curveDirectImageIso`](ComplexGeometry/Sheaf/DirectImage/Curve/CurveDirectImage.lean) identifies $\mathcal O_B$ with $p_*\mathcal O_X$. Pullback is [injective on the Picard group](ComplexGeometry/Curve/Picard/Pullback.lean), so it detects triviality and preserves the order of a line bundle class.

For a given function $g\colon B\to\mathbb C$, [holomorphicity on an open set](ComplexGeometry/Curve/Chart/CurveHolomorphic.lean) can be tested on $g\circ p$ over the inverse image. It suffices that the holomorphic surjection $p$ be open or closed. Neither test requires connected fibers or second countability.

For instance, to test $g$ on an open set $U\subseteq\mathbb C$, test $z\mapsto g(z^2)$ wherever $z^2\in U$. This works even when $0\in U$. The identity function upstairs cannot descend along $z\mapsto z^2$, since it takes different values at $1$ and $-1$. The [branched projection examples](Tests/Examples.lean) check holomorphicity on open sets and prove that global pullback is not surjective.

Why does descent still assume openness? On $\mathbb P^1\sqcup\mathbb P^1$, take the identity on the first copy and a constant map on the second, both with target $\mathbb P^1$. The map is proper and surjective. Every regular fiber is a single point, but a function taking different constant values on the two copies cannot descend.

### Sections on regular fibers

Let $p\colon X\to B$ be a proper holomorphic map from a finite-dimensional Hausdorff complex manifold to a Hausdorff complex curve. Assume the base is preconnected. Fix a holomorphic line bundle $L$ on $X$. There is a lower bound for [the section dimensions on the regular fibers](ComplexGeometry/Fibration/DirectImage/Frame/RegularFiberDimension.lean). The [jump theorem](ComplexGeometry/Fibration/BaseChange/RegularSectionJump.lean) says that this bound is attained at every regular value outside a closed discrete subset of $B$. The [vanishing example](FirstSteps.md#vanishing-on-a-regular-fiber) starts with just one regular fiber that has no nonzero sections.

Now assume $X$ is preconnected. For this second result, $B$ can be any complex curve. Suppose that outside a closed discrete subset every value is regular and every fiber has section dimension one. Then the [direct image is a line bundle](ComplexGeometry/Fibration/DirectImage/RankOne/GenericDirectLine.lean) on **all** of $B$. No condition on the dimension at the exceptional values is needed. The rank condition forces surjectivity, and properness then implies that the base is Hausdorff.

The assumption on $X$ in the direct image theorem matters. For the map from $\mathbb P^1\sqcup\mathbb P^1$ above, the trivial line bundle has a one-dimensional space of sections on every regular fiber. But the second component contributes a nonzero section of the direct image supported at just one point. Such a section cannot occur in a line bundle.

### Stein factorization over a curve

Let $p\colon X\to B$ be a proper holomorphic surjection from a connected Hausdorff complex manifold of finite dimension to a complex curve. Properness and surjectivity imply that $B$ is Hausdorff. Then $p=r\circ q$ for proper holomorphic surjections $q\colon X\to C$ and $r\colon C\to B$ through a connected Hausdorff complex curve. The fibers of $q$ are connected. Each fiber of $r$ is finite, and its cardinality is the number of connected components of the corresponding fiber of $p$. See [`exists_stein_factorization_curve`](ComplexGeometry/Fibration/Stein/Factorization.lean).

### Cartan–Serre finiteness for coherent sheaves on compact complex manifolds

If $X$ is compact and $\mathcal F$ is coherent, then $H^q(X,\mathcal F)$ is finite-dimensional over $\mathbb C$ for every $q\ge 0$.

See [`IsCoherent.finiteDimensional_cohomology`](ComplexGeometry/Sheaf/Coherent/CartanSerre.lean).

### Holomorphic sections of a Mathlib vector bundle

For a holomorphic vector bundle $V$ on $X$ with model fiber $F$, [`BundleSections.moduleSheaf`](ComplexGeometry/Sheaf/Bundle/Sections.lean) gives the $\mathcal O_X$-module $\mathcal V$ of holomorphic sections. On any open set, restriction and multiplication by holomorphic functions act pointwise. The complex-linear isomorphism `BundleSections.cohomologyZero` identifies $H^0(X,\mathcal V)$ with Mathlib's `ContMDiffSection` for the complex model.

When $F$ is finite-dimensional, `BundleSections.hasLocalFrames` gives local frames of rank $\dim_{\mathbb C}F$. These constructions need no compactness or separation assumptions on $X$. If $X$ is a compact Hausdorff complex manifold, `BundleSections.finiteDimensional_cohomologyZero` gives finite-dimensionality in degree zero even when the base model has no finite-dimensionality hypothesis. If the base model is also finite-dimensional, the [finiteness theorem](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Dolbeault.lean) then applies in every degree. See [the examples with a vector bundle and the tangent bundle](FirstSteps.md#from-a-mathlib-vector-bundle-to-its-sheaf-of-sections).

For a line bundle $V$ with model fiber $\mathbb C$, the [comparison of section sheaves](ComplexGeometry/LineBundle/Section/BundleComparison.lean) identifies $\mathcal V$ with the sheaf of `LineCocycle.ofBundle E V`. On each open set, it sends a section to its coefficients in the preferred frames. The comparison commutes with restriction and induces the complex-linear isomorphisms `LineCocycle.ofBundleCohomologyEquiv E V q` in all degrees. [In degree zero](FirstSteps.md#from-a-mathlib-line-bundle-to-its-cohomology), the map agrees pointwise with `LineCocycle.ofBundleSectionsEquiv E V`.

The [biholomorphism of total spaces](ComplexGeometry/LineBundle/Section/TotalSpaceComparison.lean) from $V$ to the bundle glued from its cocycle preserves the projection to $X$. On each fiber it is the complex-linear isomorphism given by the preferred frame. The inverse reconstructs the vector from its coefficient. The total spaces may lie in larger universes than those used for sheaf cohomology.

For two line bundles $V,W$ with sheaves of sections $\mathcal V,\mathcal W$, [the tensor comparison](ComplexGeometry/LineBundle/Section/BundleOperations.lean) identifies $\mathcal V\otimes_{\mathcal O_X}\mathcal W$ with the section sheaf of the tensor product of their cocycles. On pure tensors it multiplies the two scalar coefficients. The dual comparison identifies $\mathcal V^\vee$ with the section sheaf of the cocycle for maps from $V$ to the trivial line. The product of the dual coefficient and the coefficient of a section recovers their evaluation, also after restricting to a smaller open set.

The [fiber maps](ComplexGeometry/LineBundle/Section/BundleFiberOperations.lean) act on the algebraic tensor product $V_x\otimes_{\mathbb C} W_x$ and on the dual $V_x^*$. The tensor map takes $v\otimes w$ to the product of the preferred coefficients. The dual map sends $\varphi$ to its value on the vector with coefficient $1$. These are linear identifications on each fiber.

For a holomorphic map $f$ into $X$, [the pullback comparison](ComplexGeometry/LineBundle/Section/BundlePullback.lean) identifies the cocycle of the pullback bundle with the pullback of the cocycle. On sections the pullback takes the value $s(f(x))$ at $x$. See [the three calculations](FirstSteps.md#tensor-products-duals-and-pullbacks-of-line-bundles).

### Local frames of fixed rank

For a sheaf $N$ of modules over $\mathcal O_X$, [local frames of rank $r$](ComplexGeometry/Sheaf/Module/Rank/LocalFrameComparison.lean) are equivalent to Mathlib local generator data for which every map from a free sheaf is an isomorphism and every indexing set is equivalent to `Fin r`. This equivalence already holds on a charted space. Isomorphic sheaves have local frames of the same rank. On a finite-dimensional Hausdorff complex manifold, `HasLocalFrames.isCoherent_of_manifold` gives coherence without a compactness assumption.

On a finite-dimensional complex manifold, the [criterion using fibers](ComplexGeometry/Sheaf/Module/Rank/LocalFrameComparison.lean) lets you give separate proofs that $N$ is locally free and of finite type. The remaining condition is that the complex dimension of $N_x/\mathfrak m_x N_x$ equals $r$ for every point $x$. On a preconnected manifold with a specified point, one fiber suffices. On the empty manifold every finite rank works. See [the examples](FirstSteps.md#check-the-rank-of-a-locally-free-sheaf).

### Comparing sheaf cohomology with ANNS

For a complex manifold $X$ of dimension $n$, choose complex linear coordinates on its model space. In `ANNSComparison`, [`coordinateAtlas` and `pure`](ComplexGeometry/Sheaf/Comparison/ANNS/Atlas.lean) give an ANNS atlas of pure dimension $n$. The same file proves that the two notions of holomorphic function agree. The resulting isomorphism `structureIso` of sheaves of rings preserves complex constants.

For any $\mathcal O_X$-module $\mathcal F$, [`derivedEquiv`](ComplexGeometry/Sheaf/Comparison/ANNS/Derived.lean) gives a complex-linear isomorphism from ANNS cohomology after restriction of scalars to $H^q(X,\mathcal F)$ for every $q\geq 0$. See [`lineComparison`](ComplexGeometry/Sheaf/Comparison/ANNS/LineCohomology.lean) for line bundles and [`cohomologyViaFrames`](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Presentation.lean) for modules with local frames of fixed finite rank.

For a holomorphic line bundle $L$, [`canonicalIso`](ComplexGeometry/Sheaf/Comparison/ANNS/Canonical/CanonicalLine.lean) identifies the sheaf of top forms with the canonical line, and [`SheafMatch.twistIso`](ComplexGeometry/Sheaf/Comparison/ANNS/InternalHom/Twist.lean) identifies the coefficients $L^\vee\otimes\Omega_X^n$ with $\mathcal{H}om(L,K_X)$. [`dualComparison`](ComplexGeometry/Sheaf/Comparison/ANNS/InternalHom/Cohomology.lean) compares their cohomology in the same degree.

### Harmonic representatives and the Dolbeault index

Let $X$ be a compact Hausdorff complex manifold of complex dimension $n$. Let $\mathcal F$ be an $\mathcal O_X$-module with [local frames of fixed finite rank](ComplexGeometry/Sheaf/Module/Rank/LocalFrames.lean), and let $E$ be the holomorphic vector bundle [constructed from these frames](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Presentation.lean). The [bundle-valued Dolbeault group](ComplexGeometry/Sheaf/Dolbeault/Bundle.lean) is the quotient of closed forms by exact forms. It requires no metric. For forms of type $(0,q)$, `bundleDolbeaultZeroEquiv` gives a complex-linear isomorphism

$$
H^{0,q}_{\bar\partial}(X,E) \simeq H^q(X,\mathcal F)
$$

for every $q\geq 0$. The [finiteness and vanishing theorems](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Dolbeault.lean) give finite dimension in every degree and vanishing for $q\gt n$. Both take the proof of local frames directly.

Choose Hermitian metrics on $X$ and $E$. Under this comparison every sheaf cohomology class has a [unique harmonic representative](FirstSteps.md#forms-with-bundle-coefficients). The [operator](ComplexGeometry/Analysis/FrechetHodge/Dolbeault.lean) $D^+=\bar\partial+\bar\partial^*$ from even to odd smooth $(0,q)$-forms with values in $E$ has finite-dimensional kernel and cokernel. Its index satisfies

$$
\dim_{\mathbb C}\ker D^+ - \dim_{\mathbb C}\mathop{\mathrm{coker}}\nolimits D^+
= \sum_{q=0}^n (-1)^q \dim_{\mathbb C} H^q(X,\mathcal F)
= \chi(X,\mathcal F).
$$

Use [`dolbeaultOperatorIndex`](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Index.lean) with a proof that $\mathcal F$ has local frames of some fixed rank. It chooses coordinates and metrics internally. `dolbeaultOperatorIndex_eq_operator` compares it with any choice of coordinates and metrics. Apply `dolbeaultOperatorIndex_eq_eulerChar` and then the [alternating sum formula](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Euler.lean) to obtain the displayed sum. Isomorphic sheaves have the same index. [Compute it for the trivial line on the sphere.](FirstSteps.md#compute-the-dolbeault-index)

For scalar forms of all types, let $\Omega_X^p$ be the [sheaf of holomorphic $p$-forms](ComplexGeometry/Sheaf/HolomorphicForm/Basic.lean). [`typedDolbeaultEquiv`](ComplexGeometry/Manifold/Hermitian/Dolbeault.lean) gives

$$
H^{p,q}_{\bar\partial}(X) \simeq H^q(X,\Omega_X^p)
$$

for all $p,q\geq 0$. The spaces are finite-dimensional and vanish if $p\gt n$ or $q\gt n$. Given a Hermitian metric $g$ on $X$, the inverse of [`g.harmonicDolbeaultEquiv`](ComplexGeometry/Manifold/Hermitian/Hodge.lean) gives the [unique harmonic representative](FirstSteps.md#find-a-harmonic-representative) with the constant metric on the trivial line. For another metric on the line, [`g.scalarMetricComparison`](ComplexGeometry/Manifold/Hermitian/ScalarHarmonic.lean) sends the representative to the one with the same cohomology class. All these statements hold on compact Hausdorff complex manifolds without a Kähler assumption.

For forms with values in a bundle, let $\mathcal F$ and $E$ be as at the beginning of this section, and let $\Omega_X^p\otimes\mathcal F$ be the [tensor product over $\mathcal O_X$](ComplexGeometry/Sheaf/HolomorphicForm/Coefficients.lean). [`bundleDolbeaultSheafEquiv`](ComplexGeometry/Sheaf/Dolbeault/BundleComparison.lean) gives

$$
H^{p,q}_{\bar\partial}(X,E) \simeq H^q(X,\Omega_X^p\otimes\mathcal F)
$$

for all $p,q\geq 0$. The spaces are finite-dimensional and vanish if $p\gt n$ or $q\gt n$. For Hermitian metrics on $X$ and $E$, the inverse of [`bundleHarmonicEquiv`](ComplexGeometry/Manifold/Hermitian/BundleHarmonic.lean) gives the unique harmonic representative. For $p=0$ this is [the comparison for $(0,q)$-forms above](FirstSteps.md#take-the-class-of-a-bundle-valued-form) by `bundleDolbeaultSheafEquiv_zero`, after the identification $\Omega_X^0\otimes\mathcal F\simeq\mathcal F$. For a line bundle $L$, [evaluation on a basis of the model space](ComplexGeometry/Sheaf/HolomorphicForm/CanonicalCoefficients.lean) identifies $\Omega_X^n\otimes L$ with $K_X\otimes L$.

In other coordinates, use [`bundleDolbeaultCoordinatesEquiv`](ComplexGeometry/Sheaf/Dolbeault/BundleCoordinates.lean) to transport a class or [`bundleHarmonicCoordinatesEquiv`](ComplexGeometry/Manifold/Hermitian/BundleHarmonicCoordinates.lean) to transport a harmonic representative. The second map also allows changes of both metrics. In each case the requirement that the image in sheaf cohomology stay fixed determines the map uniquely. For $(0,q)$-classes [`bundleDolbeaultZeroCoordinatesEquiv`](ComplexGeometry/Sheaf/Dolbeault/BundleZeroCoordinates.lean) works for a model space in any universe.

### De Rham cohomology and periods

Let $M$ be a Hausdorff, σ-compact smooth manifold with a finite-dimensional real model space. Integration over smooth singular chains gives [`deRhamPeriodEquiv`](ComplexGeometry/Manifold/OneForm/Cohomology/DeRhamPeriods.lean), a real-linear isomorphism

$$
H^k_{\mathrm{dR}}(M,\mathbb R) \simeq \mathrm{Hom}(H_k(M,\mathbb Z),\mathbb R)
$$

for every $k\geq 0$. The manifold need not be compact, connected or oriented. [`complexDeRhamPeriodEquiv`](ComplexGeometry/Manifold/OneForm/Cohomology/ComplexPeriods.lean) is the complex-linear version for forms with complex values. For a smooth map $f$, the period of $f^*a$ on $c$ is [the period of $a$ on $f_*c$](ComplexGeometry/Manifold/OneForm/Cohomology/DeRhamPullback.lean).

Integration also respects products. If $\varphi$ and $\psi$ are closed forms on $M$ of any degrees, then [`deRhamHom_wedge`](ComplexGeometry/Topology/Cohomology/DeRhamCup/Comparison.lean) proves

$$
[\varphi\wedge\psi]=[\varphi]\cup[\psi]
$$

in singular cohomology, without a sign. [`complexDeRhamHom_wedge`](ComplexGeometry/Topology/Cohomology/DeRhamCup/Complex.lean) is the same statement for forms with complex values. The exterior product also defines [products of de Rham classes](ComplexGeometry/Topology/Cohomology/DeRhamCup/ClassProduct.lean), which commute with pullback by smooth maps.

On a compact connected Riemann surface $C$, let $[C]$ be the [fundamental class](ComplexGeometry/Topology/Orientation/Curve/CurveFundamentalClass.lean). For every closed real two-form $\sigma$, its [period](ComplexGeometry/Curve/Orientation/Period.lean) on $[C]$ is the integral for the complex orientation:

$$
\langle[\sigma],[C]\rangle=\int_C\sigma.
$$

Hence the period is positive if $\sigma(v,iv)\geq 0$ for all tangent vectors $v$ and the value is positive for one of them. For a holomorphic line bundle $L$ the [first Chern class](ComplexGeometry/Curve/Chern/PointChernEvaluation.lean) satisfies $\langle c_1(L),[C]\rangle=\deg L$.

On a complex manifold, the exterior derivative gives the [holomorphic de Rham complex](ComplexGeometry/Sheaf/HolomorphicForm/Differential.lean) $\mathcal O_X\to\Omega_X^1\to\Omega_X^2\to\cdots$. On a surface, evaluating two-forms on a basis of the model space [identifies its maps](ComplexGeometry/Sheaf/HolomorphicForm/DeRhamComparison.lean) with those of the sequence used above for Euler numbers. Exactness of the complex in general degree is not included.

### Holomorphic one-forms

The [cotangent sheaf](ComplexGeometry/Sheaf/HolomorphicForm/DegreeOne.lean) is isomorphic to the sheaf of alternating holomorphic forms of degree one. On any open set this identification preserves evaluation on vectors. The [exterior derivative](ComplexGeometry/Sheaf/HolomorphicForm/DeRhamComparison.lean) agrees with the differential on functions and squares to zero. On a surface, evaluating the derivative of a one-form on an ordered basis gives the differential to the canonical line. See the [examples](FirstSteps.md#differentiate-a-holomorphic-one-form).

### Smooth forms of type (p,q)

Let $X$ be a complex manifold with a finite-dimensional model space. No separation or compactness assumption is needed here. A smooth complex-valued $k$-form is the sum of its components of type $(p,q)$ with $p+q=k$ ([`sum_typeProjection`](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/TypeDecomposition.lean)). Write $\varphi^{p,q}$ for these components. Let $\partial\varphi$ be the sum over $p+q=k$ of the $(p+1,q)$-components of $d\varphi^{p,q}$, and $\bar\partial\varphi$ the sum of the $(p,q+1)$-components. Then [`mextDerivₗ_eq_del_add_delBar`](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/Differential.lean) proves

$$
d=\partial+\bar\partial.
$$

It follows that $\partial^2=0$, $\bar\partial^2=0$ and $\partial\bar\partial+\bar\partial\partial=0$. The wedge product of forms of types $(p,q)$ and $(p',q')$ has [type $(p+p',q+q')$](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/Wedge.lean).

The Dolbeault and Serre duality comparisons with ANNS use forms described in charts. [`formEquiv`](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/Global.lean) identifies the forms of type $(p,q)$ with values in the trivial line bundle, in that description, with the smooth forms of type $(p,q)$ on $X$. The identification [commutes with $\bar\partial$](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/Differential.lean). At each point, the product of the coordinates of two forms corresponds to [the wedge product of their values](ComplexGeometry/Sheaf/Comparison/ANNS/SmoothForm/Wedge.lean).

### Hermitian metrics and the decomposition of forms

A [Hermitian metric](ComplexGeometry/Manifold/Hermitian/Metric.lean) on a complex manifold $X$ is a smooth Riemannian metric $g$ with $g(iv,iw)=g(v,w)$. Its fundamental form is $\omega(v,w)=g(iv,w)$, and the metric is Kähler if $d\omega=0$. Conversely, a smooth real two-form that is invariant under $i$ and satisfies $\omega(v,iv)>0$ for $v\neq0$ is [the fundamental form of a Hermitian metric](ComplexGeometry/Manifold/Hermitian/OfForm.lean). No separation assumption is needed so far. In particular, if $X$ is Hausdorff, a positive curvature form of a holomorphic line bundle is the fundamental form of a Kähler metric.

Let $X$ be compact and Hausdorff. A Hermitian metric [exists](ComplexGeometry/Manifold/Hermitian/Metric.lean). Write $A^{p,q}(X)$ for the smooth forms of type $(p,q)$ and $\mathcal H^{p,q}$ for the harmonic ones, the kernel of $\bar\partial\bar\partial^*+\bar\partial^*\bar\partial$. The [$L^2$ inner product](ComplexGeometry/Manifold/Hermitian/Pointwise.lean) of forms of type $(p,q)$ is the integral of their pointwise inner product for the volume $\omega^n/n!$. If $b_1,\dots,b_{2n}$ is a real orthonormal basis of a tangent space, the pointwise inner product is the sum of $\varphi(b_J)\overline{\psi(b_J)}$ over the increasing $(p+q)$-tuples $J$. The operator $\bar\partial$ has [a unique adjoint](ComplexGeometry/Manifold/Hermitian/InnerProduct.lean) $\bar\partial^*$, and [`delBar_decomposition`](ComplexGeometry/Manifold/Hermitian/Decomposition.lean) proves the orthogonal decomposition

$$
A^{p,q}(X)=\mathcal H^{p,q}\oplus\bar\partial A^{p,q-1}(X)\oplus\bar\partial^*A^{p,q+1}(X)
$$

with $\mathcal H^{p,q}$ finite-dimensional. For $q=0$ the second summand is zero. [Harmonic forms](ComplexGeometry/Manifold/Hermitian/InnerProduct.lean) are those with $\bar\partial\varphi=0$ and $\bar\partial^*\varphi=0$. For $q=0$ the second condition is absent. The metric need not be Kähler. The statement for scalar forms does not ask for linear coordinates on the model space. Its definitions use one [fixed choice](ComplexGeometry/Manifold/Hermitian/ModelCoordinates.lean), which does not appear in the formula above for the pointwise inner product.

For bundle-valued forms, [`presentation_decomposition`](ComplexGeometry/Manifold/Hermitian/Bundle.lean) uses the Borel measurable space on $X$, a Hermitian metric on $X$, and a metric on a bundle presented in the fixed coordinates. For a locally free sheaf of fixed finite rank, `bundle_decomposition` applies this result to the bundle recovered from local frames. Both return a proof `d` of `BundleHodgeDecomposition`, the instance of `IsHodgeDecomposition` for the bundle and its $L^2$ orthogonality relation. Use `d.finiteDimensional` for finiteness, `d.isCompl` for the harmonic complement of the sum of the two images, and `d.disjointExactCoexact` for their trivial intersection. The three orthogonality statements are `d.harmonicOrthogonalExact`, `d.harmonicOrthogonalCoexact`, and `d.exactOrthogonalCoexact`. See the [example](FirstSteps.md#forms-with-bundle-coefficients).

### Kähler identities

Keep the compact Hausdorff $X$ and the Hermitian metric above. On smooth complex-valued forms of degree $k$ let $L\varphi=\omega\wedge\varphi$. The operators $L$, $\partial$, $\bar\partial$ and $d$ have [adjoints](ComplexGeometry/Manifold/Hermitian/Adjoint.lean) $\Lambda$, $\partial^*$, $\bar\partial^*$ and $d^*=\partial^*+\bar\partial^*$ for the $L^2$ inner product, and the inner product determines them. If the metric is Kähler, then [`lefschetzAdjoint_delBar` and `lefschetzAdjoint_del`](ComplexGeometry/Manifold/Hermitian/KahlerIdentities.lean) prove

$$
[\Lambda,\bar\partial]=-i\,\partial^*,\qquad[\Lambda,\partial]=i\,\bar\partial^*.
$$

Write $\Delta_D=DD^*+D^*D$ for $D=d,\partial,\bar\partial$. The [same file](ComplexGeometry/Manifold/Hermitian/KahlerIdentities.lean) proves

$$
\Delta_d=2\Delta_{\bar\partial}=2\Delta_\partial.
$$

For one-forms the first two identities read $\Lambda\bar\partial\varphi=-i\partial^*\varphi$ and $\Lambda\partial\varphi=i\bar\partial^*\varphi$. These are the identities for $\Lambda$ in part ii) and the equality of Laplacians in part iii) of Huybrechts, Proposition 3.1.12. The commutator $\Lambda L-L\Lambda=n-k$ on forms of degree $k$ is [`lefschetz_commutator` and, for $k\le1$, `lefschetz_commutator_low`](ComplexGeometry/Manifold/Hermitian/Lefschetz.lean), for every Hermitian metric. Part i), the commutators of $L$ with the adjoints, and the commutation of $\Delta_d$ with the other operators are not stated for smooth forms. The operators and the identities do not use compactness, which is needed only for the inner product.

### Hodge decomposition

For a complex manifold $X$ let $H^{p,q}(X)\subseteq H^{p+q}_{\mathrm{dR}}(X,\mathbb C)$ be the space of classes that contain a closed form of type $(p,q)$. [This definition](ComplexGeometry/Manifold/Hermitian/Hodge.lean) uses neither a metric nor coordinates, and complex conjugation exchanges $H^{p,q}(X)$ and $H^{q,p}(X)$. Suppose that $X$ is compact and Hausdorff and has a Kähler metric. Then [`hodge_decomposition`](ComplexGeometry/Manifold/Hermitian/Hodge.lean) proves

$$
H^k_{\mathrm{dR}}(X,\mathbb C)=\bigoplus_{p+q=k}H^{p,q}(X).
$$

On such a manifold [`hodgePieceEquiv`](ComplexGeometry/Manifold/Hermitian/Hodge.lean) is an isomorphism $H^{p,q}(X)\simeq H^q(X,\Omega_X^p)$. It sends the class of a closed form of type $(p,q)$ to the Dolbeault class of the same form, so it does not depend on the metric.

On any compact Hausdorff complex manifold, [`typedDolbeaultEquiv`](ComplexGeometry/Manifold/Hermitian/Dolbeault.lean) identifies the quotient of $\bar\partial$-closed smooth $(p,q)$-forms by $\bar\partial$-exact forms with $H^q(X,\Omega_X^p)$. It sends the class of a closed form to `typedDolbeaultClass`. This class is the same in all linear coordinates on the model space. The comparison requires no Kähler metric.

Suppose again that the compact Hausdorff complex manifold $X$ admits a Kähler metric. For the [Hodge numbers](ComplexGeometry/Manifold/Hermitian/Hodge.lean) $h^{p,q}=\dim H^q(X,\Omega_X^p)$, the theorems `bettiNumber_eq_sum_hodgeNumber` and `hodgeNumber_symm` give

$$
b_k(X)=\sum_{p+q=k}h^{p,q},\qquad h^{p,q}=h^{q,p}.
$$

Hence the odd Betti numbers are even by `even_finrank_integralHomology`, and $b_1(X)=2\dim H^1(X,\mathcal O_X)$ by `firstBettiNumber_eq_twice_irregularity`.

For any compact Hausdorff smooth complex curve $C$ modeled on $\mathbb C$, [`firstBettiNumber_eq_two_mul_curveGenus`](ComplexGeometry/Curve/Topology/CurveBetti.lean) gives $b_1(C)=2g$ with $g=\dim_{\mathbb C} H^1(C,\mathcal O_C)$ (`curveGenus_eq_finrank_holomorphicCohomology`). The formula allows disconnected curves. The criterion that a curve of genus zero is the Riemann sphere requires connectedness.

For a connected curve as above, [`firstBettiNumber_eq_zero_iff_sphere`](ComplexGeometry/Curve/Topology/CurveBetti.lean) gives $b_1(C)=0$ if and only if $C$ is biholomorphic to the Riemann sphere. This criterion works in any universe. The [universe comparison](FirstSteps.md#apply-a-theorem-stated-in-type) gives a small copy, and the first Betti number agrees with that of the original curve.

For the classical statements, see Daniel Huybrechts, [*Complex Geometry: An Introduction*](https://link.springer.com/book/10.1007/b137952) (2005), Definition 2.6.20 and Corollary 2.6.21 on p. 109 for Dolbeault cohomology, and Corollary 3.2.12 on p. 129 for the Hodge decomposition and conjugation. The book states the Dolbeault comparison without compactness. The comparison here assumes compactness. For Hodge numbers and their symmetry, see Definition 2.2.23 on p. 73 and the Hodge diamond on p. 138.

### The del-delbar lemma

Let $\varphi$ be a smooth form of type $(p,q)$ with $p+q\ge2$ on a compact Hausdorff complex manifold that has a Kähler metric. If $d\varphi=0$ and $\varphi$ is $\partial$-exact or $\bar\partial$-exact, or if $\varphi$ is $d$-exact, then $\varphi=\partial\bar\partial u$ for a smooth form $u$ of degree $p+q-2$. The three cases are [`del_delBar_of_del_exact`, `del_delBar_of_delBar_exact` and `del_delBar_of_exact`](ComplexGeometry/Manifold/Hermitian/DelDelBar.lean). If $\varphi$ has type $(p,q)$ with $p,q\ge1$, then `exists_typed_potential` replaces $u$ by a form of type $(p-1,q-1)$.

In degree one the same hypotheses give $\varphi=0$: this is `eq_zero_of_del_exact_one`, `eq_zero_of_delBar_exact_one` and `eq_zero_of_exact_one` in the same file.

### The hard Lefschetz theorem

Let $X$ be a compact Hausdorff complex manifold of dimension $n$ with a Kähler metric, and let $\kappa\in H^2_{\mathrm{dR}}(X,\mathbb C)$ be the class of its fundamental form. For $k\le n$ the theorem [`hard_lefschetz`](ComplexGeometry/Manifold/Hermitian/HardLefschetz.lean) states that

$$
H^k_{\mathrm{dR}}(X,\mathbb C)\longrightarrow H^{2n-k}_{\mathrm{dR}}(X,\mathbb C),\qquad a\longmapsto a\,\kappa^{n-k}
$$

is bijective. Here $a\,\kappa^r$ is obtained from $a$ by $r$ successive products with $\kappa$, and the product of classes is the one given by the exterior product. For $k\le n$ let $P^k$ be the kernel of the product with $\kappa^{n-k+1}$ on $H^k_{\mathrm{dR}}(X,\mathbb C)$. The theorem [`lefschetz_decomposition`](ComplexGeometry/Manifold/Hermitian/HardLefschetz.lean) proves, for $k\le n$,

$$
H^k_{\mathrm{dR}}(X,\mathbb C)=\bigoplus_{0\le2i\le k}P^{k-2i}\,\kappa^i.
$$

Both statements depend on the metric only through $\kappa$. For the product alone, `classLefschetz_apply` identifies `classLefschetz c k a` with right multiplication of $a$ by any degree-two class $c$ on a $\sigma$-compact Hausdorff complex manifold with a finite-dimensional model. The product with $\kappa$ sends $H^{p,q}(X)$ to $H^{p+1,q+1}(X)$ by `classLefschetz_mem_hodgePiece`. The decomposition of $P^k$ by types and the description of $P^k$ as the kernel of the adjoint of the product with $\kappa$ are not stated.

### Integral first Chern classes

Use [`L.firstChernLift`](ComplexGeometry/LineBundle/Chern/Comparison.lean) with `Singular.IntegralCohomology X 2`. The [integral comparison](ComplexGeometry/Topology/Cohomology/Integral/IntegralCohomology.lean) sends it to the exponential class `L.firstChern`. It preserves pullbacks and evaluation on integral cycles. The [examples](FirstSteps.md#compute-an-integral-first-chern-class) include a tensor product and a line of degree one on the Riemann sphere.

To evaluate the same integral class in the convention used for Euler classes, use [`Singular.integralEvaluationEquiv`](ComplexGeometry/Topology/Cohomology/Linear/AbelianGroups.lean). This equivalence identifies two scalar actions of $\mathbb Z$. For a connected, locally compact, second-countable Hausdorff base the image of `L.firstChernLift` is [`-L.eulerClass`](ComplexGeometry/LineBundle/Euler/UniversalChernSign.lean). Both sides are integral classes.

### The Lefschetz theorem on (1,1)-classes

Let $X$ be a Hausdorff complex manifold that is $\sigma$-compact, for example compact, and let $a\in H^2(X,\mathbb Z)$. Its class in $H^2_{\mathrm{dR}}(X,\mathbb C)$ is [`integralDeRhamClass`](ComplexGeometry/LineBundle/Chern/OneOneClass.lean), the class whose periods are the values of $a$ on integral homology. If this class contains a closed form of type $(1,1)$, then [`lefschetz_one_one`](ComplexGeometry/LineBundle/Chern/OneOneClass.lean) gives a holomorphic line bundle $L$ with

$$
c_1(L)=a,
$$

where $c_1(L)$ is the class of the exponential sequence. The theorem `exists_firstChern_of_typeProjection_eq_zero` in the same file needs only a closed form whose component of type $(0,2)$ is zero. No metric is used. The space $H^{1,1}(X)$ of the classes that contain a closed form of type $(1,1)$ is defined for every complex manifold, as in [Hodge decomposition](#hodge-decomposition). It is a direct summand of $H^2_{\mathrm{dR}}(X,\mathbb C)$ if $X$ is compact and has a Kähler metric.

If $X$ is compact and connected, then $a$ is the first Chern class of a holomorphic line bundle exactly when its de Rham class is in $H^{1,1}(X)$. This is [`exists_firstChern_iff_mem_hodgePiece`](hrr/ComplexGeometryHRR/ChernWeil/ChernType.lean) in the optional package, in the namespace `IndexInterop.ChernWeil`.

The proof uses a statement on real forms. If the periods of a closed two-form are the values of the class of a Čech cocycle $c$ of an arbitrary open cover, then [`exists_local_data`](ComplexGeometry/Topology/Cohomology/CechDeRham/LocalData.lean) gives primitives $\alpha_i$ of the form on the members of the cover and functions on the intersections whose differences at the ends of smooth paths are the integrals of $\alpha_j-\alpha_i$. The coboundary of these functions is $-c$.

### The Hodge index theorem

Let $X$ be a compact connected Hausdorff complex surface with a Kähler metric. Write $H^{1,1}(X,\mathbb R)$ for the real de Rham classes of degree two whose complexifications are in $H^{1,1}(X)$. Its dimension is $h^{1,1}$ by [`finrank_realHodgePiece`](ComplexGeometry/Manifold/Hermitian/RealHodge.lean). The theorem [`hodge_index`](ComplexGeometry/Surface/Intersection/HodgeIndex/Index.lean) states that the intersection form on $H^{1,1}(X,\mathbb R)$ has signature

$$
(1,\,h^{1,1}-1).
$$

In particular the form is nondegenerate on this subspace. Both `hodge_index` and the following negativity statement take a proof of existence of a Kähler metric. If $b\in H^{1,1}(X,\mathbb R)$ has $b^2>0$, then $a^2<0$ for every nonzero $a\in H^{1,1}(X,\mathbb R)$ with $a\cdot b=0$, by `intersectionForm_neg_of_orthogonal` in the same file.

The intersection form is the topological one, the cup product evaluated on the fundamental class of the complex orientation, by [`deRhamIntersectionForm_eq_surfaceRealIntersectionForm`](ComplexGeometry/Surface/Intersection/Pairing/DeRham.lean). On every compact connected Hausdorff complex surface, with or without a Kähler metric, it is given on closed real two-forms by

$$
[\sigma]\cdot[\tau]=\int_X\sigma\wedge\tau
$$

by [`surfaceRealIntersectionForm_eq_integrated`](ComplexGeometry/Surface/Orientation/ProductPeriod.lean). This uses the compatibility of the exterior product with the cup product, and `deRhamPeriod_surfaceFundamentalClass` in the same file: the period of a closed four-form on the fundamental class is its integral. The signature of the intersection form on all of $H^2(X,\mathbb R)$ is not stated.

### Kodaira and Nakano vanishing

Let $L$ be a holomorphic line bundle on a compact Hausdorff complex manifold $X$ of dimension $n$. A [metric](ComplexGeometry/LineBundle/Curvature/Weight.lean) on $L$ has weights $u_i$ and norm $e^{u_i}\lvert c\rvert$ in the frame of $i$. Its [curvature form](ComplexGeometry/LineBundle/Curvature/Closedness.lean) is $\theta=-2i\partial\bar\partial u_i$. The metric is [positive](ComplexGeometry/LineBundle/Curvature/Positive.lean) if $\theta(v,iv)\gt0$ for $v\neq0$. For a positive metric [`nakano_vanishing`](ComplexGeometry/Manifold/Hermitian/KodairaVanishing.lean) states that

$$
H^q(X,\Omega_X^p\otimes L)=0\qquad(p+q\gt n),
$$

and `kodaira_vanishing` in the same file is the case $H^q(X,K_X\otimes L)=0$ for $q\gt0$. The input is the positive metric on $L$. No Kähler metric is assumed, since $\theta$ is the fundamental form of one. The manifold may be disconnected. See the [example](FirstSteps.md#vanishing-for-a-positive-line-bundle).

On the Riemann sphere, [`hyperplaneWeight`](ComplexGeometry/Curve/Sphere/LineBundle/FubiniStudy.lean) is the metric on $\mathcal O(1)$ with weight $-\tfrac12\log(1+\lvert z\rvert^2)$. Its curvature form is the Fubini–Study form $\tfrac{i\,dz\wedge d\bar z}{(1+\lvert z\rvert^2)^2}$, which is positive, and `fubiniStudyMetric` is the Kähler metric with this fundamental form. The dual $\mathcal O(-1)$ has no positive metric, because $H^1(\mathbb P^1,K\otimes\mathcal O(-1))$ has dimension two.

The proof uses the Bochner–Kodaira–Nakano identity. Let $g$ be a Kähler metric on a complex manifold, which need not be compact, and let $E$ be the bundle of a locally free sheaf of fixed finite rank with a metric. Write $\partial_h+\bar\partial$ for its Chern connection, $\Theta$ for the curvature, and $\Lambda$ for the adjoint of the product with the fundamental form. On forms of type $(p,q)$ with values in $E$, [`bochner_kodaira_nakano`](ComplexGeometry/Manifold/Hermitian/BundleLaplacian.lean) states that

$$
\bar\partial\bar\partial^*+\bar\partial^*\bar\partial=\partial_h\partial_h^*+\partial_h^*\partial_h+[i\Theta,\Lambda].
$$

For a line bundle $E=L$ with the metric above and every Hermitian metric $g$, [`bundleCurvatureOperator_apply`](ComplexGeometry/Manifold/Hermitian/BundleLefschetz.lean) states that

$$
[i\Theta,\Lambda]v=\theta\wedge\Lambda v-\Lambda(\theta\wedge v)
$$

on forms of type $(p,q)$ with $p,q\gt0$. If $p=0$ or $q=0$, then $\Lambda v=0$ and the operator is $v\mapsto-\Lambda(\theta\wedge v)$, by `bundleCurvatureOperator_apply_of_eq_zero`. The same file shows that $\Lambda$ is the pointwise adjoint of the product with the fundamental form, and that for the trivial line bundle with weight zero the harmonic forms and, on a compact Hausdorff manifold, the $\bar\partial$-Laplacian are the scalar ones.

If $\theta$ is the fundamental form of $g$, then $[i\Theta,\Lambda]$ is multiplication by $p+q-n$. This is [`bundleCurvatureOperator_eq_smul`](ComplexGeometry/Manifold/Hermitian/KodairaVanishing.lean).

For the classical statements, see Demailly, [*Complex analytic and differential geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf), VII (1.3) on p. 330 and VII (3.3) a) on p. 334, and Huybrechts, Proposition 5.2.2 on p. 239. Huybrechts assumes that $X$ is Kähler.

### Hirzebruch–Riemann–Roch and Noether's formula

In the [optional package](hrr/README.md), import `ComplexGeometryHRR`. For the compact complex manifold $X$ of dimension $n$ and the locally free sheaf $\mathcal F$ of fixed finite rank above, [`hirzebruchRiemannRoch_sum`](hrr/ComplexGeometryHRR/NumericalHRR.lean) proves

$$
\sum_{q=0}^{n}(-1)^q\dim_{\mathbb C}H^q(X,\mathcal F)
=\int_X \mathrm{ch}(E)\cdot \mathrm{td}(T_X).
$$

The [characteristic number](hrr/ComplexGeometryHRR/SheafCharacteristicNumber.lean) integrates the degree $2n$ component in rational cohomology, with the real and imaginary coordinates paired in complex order. The theorem needs neither a chosen metric nor a Kähler hypothesis. [`hirzebruchRiemannRoch`](hrr/ComplexGeometryHRR/NumericalHRR.lean) uses `moduleEulerChar` on the left.

For a compact complex threefold $X$, write $t_i=c_i(T_X)$. For the sheaf $\mathcal F$ above, of rank $r$ and with Chern classes $c_i$, [`threefold_riemannRoch_sheaf`](hrr/ComplexGeometryHRR/Threefold.lean) gives

$$
24\,\chi(X,\mathcal F)=\int_X 4(c_1^3-3c_1c_2+3c_3)+6t_1(c_1^2-2c_2)+2(t_1^2+t_2)c_1+r\,t_1t_2.
$$

In particular $\chi(X,\mathcal O_X)=\frac{1}{24}\int_X t_1t_2$ by [`structureEulerChar_threefold`](hrr/ComplexGeometryHRR/Threefold.lean). For a holomorphic line bundle $L$ with $\ell=c_1(L)$,

$$
\begin{aligned}
24\,\chi(X,L)&=\int_X 4\ell^3+6t_1\ell^2+2(t_1^2+t_2)\ell+t_1t_2,\\
24\,\chi(X,T_X\otimes L)&=\int_X 12\ell^3+30t_1\ell^2+(30t_1^2-18t_2)\ell+12t_1^3-19t_1t_2+12t_3.
\end{aligned}
$$

The [two formulas](hrr/ComplexGeometryHRR/Threefold.lean) are `threefold_riemannRoch_line` and `threefold_riemannRoch_twistedTangent` in `IndexInterop`. Here $\ell$ is the rational image of minus the [Euler class](ComplexGeometry/LineBundle/Euler/LineEulerClass.lean) of $L$. On a connected threefold it also equals the rational image of the integral class from the exponential sequence, by `lineChern_eq_firstChernLift`. This comparison is not proved for disconnected threefolds. The [tangent sheaf](ComplexGeometry/Sheaf/HolomorphicDeRham/TangentSheaf.lean) is the dual of the sheaf of holomorphic one-forms. It has local frames of rank $\dim X$. Its Chern classes agree with those of the tangent bundle by `sheafChern_tangent`.

For an explicit comparison with the ANNS sheaves of sections, import [`ComplexGeometryHRR.TangentSheafIso`](hrr/ComplexGeometryHRR/TangentSheafIso.lean). Use `IndexInterop.tangentSheafIso` for the tangent sheaf and `IndexInterop.twistedTangentIso` after tensoring it with a line bundle. Both isomorphisms take a linear coordinate system. They work in any dimension and require no compactness assumption.

The formulas use the dimension of the model space. For computations in explicit coordinates, the [integral](hrr/ComplexGeometryHRR/IntegralComparison.lean), the [tangent Chern classes](hrr/ComplexGeometryHRR/TopChernNumber.lean) and the [Chern classes of the sheaf](hrr/ComplexGeometryHRR/SheafChernCoordinates.lean) agree with the corresponding constructions in every linear coordinate system. For example, when $t_1=0$ in rational cohomology, the [formula for the structure sheaf](hrr/README.md#threefolds) gives $\chi(X,\mathcal O_X)=0$.

On a compact complex manifold $X$ of any dimension $n$, connected or not, [`topChernNumber_eq_eulerChar`](hrr/ComplexGeometryHRR/TopChernNumber.lean) proves

$$
\int_X c_n(T_X)=e(X)=\sum_{i=0}^{2n}(-1)^i b_i(X).
$$

Use `topologicalEulerChar_eq_sum_bettiNumber` for the second equality and `topChernNumber_eq_sum_bettiNumber` to go directly from the integral to the sum. The proof identifies the [top Chern class](hrr/ComplexGeometryHRR/TopChernEuler.lean) of a complex vector bundle of constant rank on a compact Hausdorff space with the Euler class of its underlying oriented real bundle, in rational cohomology.

For a compact Hausdorff complex surface, [`noether_formula`](hrr/ComplexGeometryHRR/NoetherFormula.lean) gives

$$
K_X^2+e(X)=12\chi(X,\mathcal O_X).
$$

Here $K_X^2$ is the [self-intersection of the canonical bundle](ComplexGeometry/Surface/MinimalModel/CanonicalSquare.lean). With `[FiniteDimensional ℂ E]` in scope, use `rw [canonicalSquare_eq_intersectionNumber]` to express it as an intersection number before applying `omega`. In Lean, `noether_formula X d` uses the dimension proof `d : Module.finrank ℂ E = 2`. The [surface examples](hrr/README.md#noethers-formula-on-a-surface) show how to solve for `topologicalEulerChar X` and, for connected surfaces, the second Betti number. The dimension proof supplies finite dimensionality. The formulas require no finite CW type input. For connected surfaces the [applications](hrr/ComplexGeometryHRR/SurfaceTorsionRows.lean) give $(e,b_2)=(24,22)$ for K3 surfaces and $(12,10)$ for Enriques surfaces.

### Chern forms of a connection

Let $E$ be a smooth complex vector bundle of rank $r$ on a compact Hausdorff smooth manifold $M$, and let $\nabla$ be a smooth complex linear connection on $E$, given as a `CovariantDerivative` of Mathlib. In a frame write $\Gamma$ for the connection matrix and $\Omega=d\Gamma+\Gamma\wedge\Gamma$ for the curvature. There are closed forms $c_k(\nabla)$ on $M$, defined by [`connectionChernForm`](hrr/ComplexGeometryHRR/ChernWeil/ConnectionChernClass.lean), with

$$
\det\Bigl(1+\frac{i}{2\pi}\Omega\Bigr)=\sum_k c_k(\nabla)
$$

in every frame, by [`det_curvature_eq_connectionChernForm`](hrr/ComplexGeometryHRR/ChernWeil/DeterminantForm.lean). In particular $c_1(\nabla)=\frac{i}{2\pi}\operatorname{tr}\Omega$ by `connectionChernForm_one`. For every $k\geq 1$, [`deRhamSingular_connectionChernForm`](hrr/ComplexGeometryHRR/ChernWeil/ConnectionChernClass.lean) proves

$$
[c_k(\nabla)]=c_k(E)
$$

in singular cohomology with complex coefficients, where $c_k(E)$ is the image of `integralChernClass r E k`. This integral class is defined for a rank-$r$ complex vector bundle over any paracompact Hausdorff space. The lemma `integralChernClass_eq_chernClass` identifies it with the class computed using any continuous Hermitian metric. The [example with two connections](hrr/README.md#chern-forms-of-a-connection) shows how to compare their classes. By `period_connectionChernForm`, the periods of $c_k(\nabla)$ on integral cycles are the integers $\langle c_k(E),z\rangle$. For $k=0$ the form is the constant $1$. The manifold need not be connected or oriented. The comparison of classes is stated for bundles with model fiber `EuclideanSpace ℂ (Fin r)`, and the forms and the determinant formula for any finite-dimensional model fiber with a Hermitian inner product.

For a holomorphic line bundle $L$ with a metric $e^{u}\lvert\cdot\rvert$, given by a `Weight`, the Chern connection [`lineChernConnection`](hrr/ComplexGeometryHRR/ChernWeil/LineConnection.lean) is $d+2\partial u$ in each frame. `curvature_lineChernConnection` identifies $i\Omega$ with the [curvature form](ComplexGeometry/LineBundle/Curvature/Closedness.lean) $\omega=-2i\partial\bar\partial u$ of the metric, and `connectionChernForm_lineChernConnection` gives $c_1(\nabla)=\frac{1}{2\pi}\omega$. On a compact connected complex manifold [`period_weight_form`](hrr/ComplexGeometryHRR/ChernWeil/LineClass.lean) proves

$$
\int_z\omega=2\pi\,\langle c_1(L),z\rangle
$$

for every integral two-cycle $z$, where $c_1(L)$ is the class of the exponential sequence. More generally, `deRhamSingular_connectionChernForm_line` in the same file shows that the first Chern form of every smooth complex linear connection on $L$ represents the topological first Chern class `indexChern L`, also if the manifold is not connected. These statements are in the optional package and in the namespace `IndexInterop.ChernWeil`.

For a line cocycle `L`, [`IndexInterop.index_chern_euler`](hrr/ComplexGeometryHRR/LineConvention.lean) gives `indexChern L = -L.eulerClass` with the orientation conventions of the library. On a connected, locally compact, second-countable Hausdorff space, `IndexInterop.index_chern_lift` gives `indexChern L = L.firstChernLift`. Paracompactness follows from the other assumptions.

### Serre duality on compact complex manifolds

Let $X$ be a compact Hausdorff complex manifold of complex dimension $n$ and $\mathcal F$ an $\mathcal O_X$-module with [local frames of fixed finite rank](ComplexGeometry/Sheaf/Module/Rank/LocalFrames.lean). Write $\mathcal F^\vee=\mathcal{H}om(\mathcal F,\mathcal O_X)$. For $q+\ell=n$, take the cup product of two classes in the indicated order, evaluate the dual, and apply the trace on top forms. This gives a perfect pairing

$$
H^q(X,\mathcal F)\times H^\ell(X,\Omega_X^n\otimes\mathcal F^\vee)
\longrightarrow H^n(X,\Omega_X^n)\longrightarrow\mathbb C.
$$

Use [`SerreDuality.topPairing`](ComplexGeometry/Sheaf/Duality/TopPairing.lean) to evaluate it and `SerreDuality.topDualityEquiv` to obtain the isomorphism from the first space to the linear dual of the second. Its value on $x,y$ is the pairing itself. Local frames supply the exactness needed for the cup product. The formulas `topPairing_eq_of_frames` and `topDualityEquiv_eq_of_frames` show that changing the frames leaves both maps unchanged. The [examples](FirstSteps.md#pair-classes-of-complementary-degrees) use this isomorphism to test vanishing.

#### Evaluation on closed forms

Let $V$ be the bundle recovered from the local frames of $\mathcal F$. Take a closed $(0,q)$-form $v$ with values in $V$ and a closed $(n,\ell)$-form $w$ with values in $V^\vee$. The maps `bundleDolbeaultZeroEquiv` and `SerreDuality.dualBundleDolbeaultSheafEquiv` send their Dolbeault classes to the two cohomology groups above. Then [`topPairing_bundleDolbeault`](ComplexGeometry/Sheaf/Duality/BundleEvaluation.lean) gives

$$
\langle [v],[w]\rangle = \int_X \operatorname{ev}(v\wedge w).
$$

Use [`SerreDuality.bundleSerreIntegral`](FirstSteps.md#evaluate-the-pairing-on-forms) for the right side. It takes the two closed forms, with the bundle-valued form on the left. This formula requires no choice of metric or coordinates. The theorem `bundleSerreIntegral_eq_integralTopForm` also expresses the result as the integral of a smooth top form. By `topPairing_bundleDolbeault_eq_topTrace`, the pairing is the trace of its Dolbeault class. The integral depends only on the two classes in all degrees (`bundleSerreIntegral_eq_of_classes`), and it vanishes when $q+\ell\ne n$ (`bundleSerreIntegral_eq_zero`).

One can instead recover a bundle from the dual frames of $\mathcal F^\vee$. The comparison `dualBundleRecoveredEquiv` carries the class of $w$ to a class in that presentation. The equality of their images in $H^\ell(X,\Omega_X^n\otimes\mathcal F^\vee)$ characterizes this linear map uniquely. The comparison is at the level of cohomology.

#### Comparison using the canonical line

The [canonical line and its integer powers](FirstSteps.md#the-canonical-line-and-top-forms) are described by determinant transition functions. The [module isomorphism](ComplexGeometry/LineBundle/Sheaf/LocallyFree.lean) preserves the coefficients of sections in every signed degree. For a basis $b$ of $E$ with $n$ vectors, the [evaluation isomorphism](ComplexGeometry/Sheaf/HolomorphicForm/TopDegree.lean) $J_b:\Omega_X^n\to K_X$ sends a form $\omega$ to $\omega(b)$. Replacing $b$ by $b'$ multiplies $J_b$ by $\det_b(b')$.

In the presentation by the canonical line, the duality isomorphism has the form

$$
H^q(X,\mathcal F) \simeq H^\ell(X,K_X\otimes\mathcal F^\vee)^\vee.
$$

See [`SerreDuality.serreDualityEquiv`](ComplexGeometry/Sheaf/Duality/Bundle.lean). It uses a choice of linear coordinates on the model space. The equality of dimensions `finrank_serreDuality` in the same file does not mention this choice.

The corresponding pairing [`serrePairing`](ComplexGeometry/Sheaf/Duality/Pairing.lean) is perfect in both variables. Let $V$ be the holomorphic vector bundle [constructed from the local frames](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Presentation.lean) of $\mathcal F$. If closed forms $v$ of type $(0,q)$ with values in $V$ and $w$ of type $(n,\ell)$ with values in $V^\vee$ represent the two classes, then `serrePairing_integral` gives its value as $\int_X v\wedge w$, where the values are paired by evaluation. The isomorphism above integrates $w\wedge v$, so the pairing is $(-1)^q$ times it. The integral in the pairing is `SerreDuality.serreFormIntegral g v w`. One may use any Hermitian metric `g` on the chosen atlas by `serreFormIntegral_independent`.

For top holomorphic forms, integration gives the linear map

$$
\operatorname{Tr}_X:H^n(X,\Omega_X^n)\longrightarrow\mathbb C.
$$

Use [`SerreDuality.topTrace E X d`](ComplexGeometry/Sheaf/Duality/TopTrace.lean) with `d : Module.finrank ℂ E = n`, where $E$ is the model vector space of $X$. This map requires no choice of metric or coordinates. For linear coordinates $e:E\to\mathbb C^n$, write $j_e:\Omega_X^n\simeq K_X$ for [evaluation on the basis induced by $e$](ComplexGeometry/Sheaf/HolomorphicForm/TopDegree.lean). The formula `topTrace_eq_canonicalTrace` gives $\operatorname{Tr}_X(x)=T_e(H^n(j_e)(x))$ in every such coordinate system.

For a smooth form $\varphi$ of type $(n,n)$ use `SerreDuality.integralTopForm E X d`. The form is automatically $\bar\partial$-closed. The [worked example](FirstSteps.md#integrate-a-top-degree-class) uses `topTrace_typedDolbeaultClass` to prove that two forms differing by a $\bar\partial$-exact form have the same integral.

Here $T_e:H^n(X,K_X)\to\mathbb C$ is the map [`canonicalTrace`](ComplexGeometry/Sheaf/Duality/Trace.lean). On a Dolbeault class `u`, the formula `canonicalTrace_dolbeault` computes the trace as `SerreDuality.dolbeaultTrace g u`. The map `dolbeaultTrace g` is independent of the metric by `dolbeaultTrace_independent`. Both integrals use the Borel measurable space internally. If the measurable space on $X$ is already specified and Borel, `dolbeaultTrace_eq_formTrace` identifies the trace with `formTrace g` for that structure. The comparison with sheaf cohomology uses the chosen linear coordinates. For $v$ and $w$ as above, `serrePairing_eq_trace` shows that the pairing is the trace of the class of $v\wedge w$, contracted by evaluation.

For the cohomology of the canonical line, fix a class $x$ and change coordinates from $e$ to $e'$. Then [`canonicalTrace_change`](ComplexGeometry/Sheaf/Duality/CanonicalTraceCoordinates.lean) gives

$$
\det_{\mathbb C}(e\circ {e'}^{-1})\,T_{e'}(x)=T_e(x).
$$

For example, doubling a coordinate on a curve doubles $T_e$. On a class of top forms, evaluation by $j_{e'}$ contributes the compensating factor.

For the second argument, let $J_e=H^\ell(j_e\otimes\mathrm{id})$. The map on coefficients is [`HolomorphicForm.coefficientTopIso`](ComplexGeometry/Sheaf/HolomorphicForm/CanonicalCoefficients.lean). Write $P$ for `topPairing`, $P_e$ for `serrePairing`, and $D_e$ for `serreDualityEquiv`. The comparisons `topPairing_eq_serrePairing` and `topDualityEquiv_eq_serreDualityEquiv` give

$$
P(x,y)=P_e(x,J_e y)=(-1)^q D_e(x)(J_e y).
$$

If we fix a class $z$ with canonical-line coefficients and change $e$ to $e'$, the same [determinant formula](ComplexGeometry/Sheaf/Duality/PairingCoordinates.lean) as for $T_e$ holds for both $P_e(x,z)$ and $D_e(x)(z)$. For Dolbeault representatives in model coordinates $e_0$ and in any coordinates $e$, [`bundleSerreIntegral_change_coordinates`](ComplexGeometry/Sheaf/Duality/BundleEvaluationCoordinates.lean) gives

$$
\det_{\mathbb C}(e_0\circ e^{-1})\int_X\operatorname{ev}(v_e\wedge w_e)
=\int_X\operatorname{ev}(v_{e_0}\wedge w_{e_0}).
$$

Here both pairs represent the same $x\in H^q(X,\mathcal F)$ and $z\in H^\ell(X,K_X\otimes\mathcal F^\vee)$. The two computations may use different metrics and local frames. If $q+\ell\ne n$, both integrals vanish. For $q+\ell=n$, fix $y$ with top-form coefficients and use $J_e y$ in each coordinate system. The determinant then cancels and both values are $P(x,y)$.

The canonical-line pairing is also a cup product. By [`serrePairing_eq_cup`](ComplexGeometry/Sheaf/Duality/Cup.lean) it is the composite, without a sign, of the cup product

$$
H^q(X,\mathcal F)\times H^\ell(X,K_X\otimes\mathcal F^\vee)\to H^n(X,\mathcal F\otimes(K_X\otimes\mathcal F^\vee)),
$$

the evaluation $a\otimes(b\otimes u)\mapsto u(a)b$ and the trace. The [cup product](ComplexGeometry/Sheaf/Cohomology/Cup/Basic.lean) is normalized by $\delta x\cup y=\delta(x\cup y)$ and $x\cup\delta y=(-1)^p\delta(x\cup y)$ for $x$ of degree $p$. See the [conventions](Conventions.md#cup-products-and-serre-duality).

For a holomorphic line bundle $L$, take $N=L$ and use `L.hasLocalFrames`. The [duality isomorphism](ComplexGeometry/Sheaf/Duality/TopPairing.lean) then gives

$$
H^q(X,L) \simeq H^\ell(X,\Omega_X^n\otimes L^\vee)^\vee.
$$

To use classes with values in $\mathcal{H}om(L,K_X)$, [evaluate the top forms on a basis](ComplexGeometry/Sheaf/Duality/LineTopPairing.lean). On the transported input, [`LineCocycle.serreCohomologyEquiv`](ComplexGeometry/LineBundle/Cohomology/SerreDuality.lean) gives $(-1)^q$ times the value of `topDualityEquiv`. For $q=n$, `lineTopSectionsEquiv` identifies the second space before dualizing with the space of holomorphic bundle maps $L\to K_X$. The sign is $(-1)^n$ for `topCohomologyEquiv`. With a fixed canonical-valued input, [both of these line-bundle formulas](ComplexGeometry/Sheaf/Duality/LinePairingCoordinates.lean) change by the same determinant as the trace. For $q\gt n$, $H^q(X,L)=0$.

The construction transports [Serre duality in ANNS](vendor/ANNS/ChapterIII/SerreSheafDuality.lean) through the comparison maps above. For the comparison of integrals in arbitrary linear coordinates, import `ComplexGeometry.Sheaf.Duality.TopTraceCoordinates`. Its formula `integralTopForm_eq_coordinates` uses the inverse of the comparison of typed forms with scalar forms in those coordinates.

On a compact connected Hausdorff Riemann surface $C$, [`curveTopCohomologyEquiv`](ComplexGeometry/Curve/Residue/Trace/TopTrace.lean) identifies $H^1(C,\Omega_C^1)$ with $H^1(C,K_C)$ by evaluating one-forms on $1$. Use `curveTopIso_hom_app` for the value at a point of an open set. The integral trace `topTrace` is $-2\pi i$ times the [residue trace](ComplexGeometry/Curve/SerreDuality/Naturality.lean) of the resulting class. For a linear coordinate $e:\mathbb C\to\mathbb C^1$, [`canonicalTrace_eq_serreTrace`](ComplexGeometry/Curve/Residue/Trace/Residue.lean) gives the factor $-2\pi i\,e(1)$ on the canonical line. The minus sign comes from the [comparison of Dolbeault classes with connecting maps](Conventions.md#cup-products-and-serre-duality) in degree one.

On the Riemann sphere, the principal part $dz/z$ at zero gives a [class with residue trace one](ComplexGeometry/Curve/Sphere/Residue/LogClass.lean) in $H^1(\mathbb P^1,K_{\mathbb P^1})$. Its inverse image in $H^1(\mathbb P^1,\Omega^1)$ has integral trace $-2\pi i$. For a smooth function $\chi$ equal to one near zero and zero on $[1,\infty)$, set $\rho=\chi(|z|^2)$. The smooth $(1,1)$-form [`RiemannSphere.topLogForm`](ComplexGeometry/Curve/Sphere/Residue/TopLogForm.lean) is $-\bar\partial\rho\wedge dz/z$ on the punctured affine chart and vanishes near zero and infinity. Its class is the negative of that inverse image. Its integral is therefore $2\pi i$. The [examples](FirstSteps.md#check-the-sign-of-the-residue-on-the-sphere) check both integrals and evaluate the smooth form on $(1,i)$. To [transport this class](ComplexGeometry/Curve/Sphere/Residue/TopLogFormCoordinates.lean) using a linear coordinate $e$, apply `topLogForm_class_coordinates`. The resulting class is $-e(1)^{-1}$ times `sphereLogClass`. For the representative in that coordinate, import [`ComplexGeometry.Curve.Sphere.Residue.DolbeaultClass`](ComplexGeometry/Curve/Sphere/Residue/DolbeaultClass.lean) and use `RiemannSphere.exists_logForm`. The [formula `formEquiv_eq_topLogForm`](ComplexGeometry/Curve/Sphere/Residue/TopLogFormDisplay.lean) identifies the resulting form with `topLogForm` for the same cutoff.

## Holomorphic elliptic bundles over elliptic curves

For a holomorphic fiber bundle with elliptic base and elliptic fiber, the first Betti number is 2, 3 or 4. These cases give a bi-elliptic surface, a primary Kodaira surface or a complex torus, respectively. This classification requires the bundle structure. The existence of one smooth elliptic fiber alone does not supply it.

See [`HasEllipticBundle.classification`](ComplexGeometry/Surface/EllipticBundle/Torus.lean).
