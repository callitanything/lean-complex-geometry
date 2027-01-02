# Conventions and their relation to the textbooks

This page lists the conventions of the library that differ from one of the following books, or on which the books differ among themselves. It was last updated on 2027-01-02.

- **D**: J.-P. Demailly, *Complex analytic and differential geometry*, version of 21 June 2012.
- **H**: D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005.
- **B**: W. Barth, K. Hulek, C. Peters and A. Van de Ven, *Compact Complex Surfaces*, second edition, Springer, 2004.

The page lists the differences we found. The comparison is not complete, and a statement that is not listed here has not necessarily been compared with these books. Corrections are welcome in an issue.

## Line bundles and transition functions

| Convention of the library | In the books | Translation |
|---|---|---|
| [`LineCocycle.factor i j x`](ComplexGeometry/LineBundle/Basic.lean) expresses frame `i` as a multiple of frame `j`. Coefficients of a section change by `L.coeff s j x = L.factor i j x * L.coeff s i x` | D II §3 writes $G_{\alpha\beta}=F_\alpha^{-1}\circ F_\beta$ with the relation $G_{\alpha\gamma}=G_{\alpha\beta}G_{\beta\gamma}$ | `factor i j` is the function $g_{ji}$ of the books |

## Chern classes and fundamental classes

Use [`L.firstChernLift`](ComplexGeometry/LineBundle/Chern/Comparison.lean) for the integral class $c_1(L)$. Its image under `Singular.integralCohomologyEquiv` is the exponential class [`L.firstChern`](ComplexGeometry/LineBundle/Chern/Basic.lean). The fundamental class $[C]$ of a compact curve is [`curveFundamentalClass`](ComplexGeometry/Topology/Orientation/Curve/CurveFundamentalClass.lean). On a compact connected curve the signs are fixed by two theorems.

- The period of a closed two-form on $[C]$ is its integral for the complex orientation ([`deRhamPeriod_curveFundamentalClass`](ComplexGeometry/Curve/Orientation/Period.lean)). In particular, a form that is positive on the pairs $v,iv$ has positive period.
- $\langle c_1(L),[C]\rangle=\deg L$ ([`chernPeriods_curveFundamentalClass`](ComplexGeometry/Curve/Chern/PointChernEvaluation.lean)). The value for $\mathcal O(1)$ on $\mathbb P^1$ is $1$.

[`curveClass`](ComplexGeometry/Curve/Degree/CurveChernPeriod.lean) is the image of $[C]$ under a holomorphic map from $C$.

The fundamental class of a compact complex surface is [`surfaceFundamentalClass`](ComplexGeometry/Surface/Orientation/FundamentalClass.lean), the class of `complexFundamentalOrientation`. If the surface is connected, the period of a closed four-form on this class is its integral for the complex orientation ([`deRhamPeriod_surfaceFundamentalClass`](ComplexGeometry/Surface/Orientation/ProductPeriod.lean)). The same construction on a compact connected curve gives $-[C]$, which is why `curveFundamentalClass` is defined with a minus sign.

| Convention of the library | In the books | Translation |
|---|---|---|
| `LineCocycle.firstChern` is the image of $L$ under the connecting map of the exponential sequence with $f\mapsto e^{2\pi i f}$ | The same definition in D V (9.2), H 2.2.13 and B I.6.1. H defines $c_1$ by curvature in 4.4.8, and in 4.4.12 finds the opposite sign for the connecting map | None. The value $1$ for $\mathcal O(1)$ on $\mathbb P^1$ is also the normalization in H, Remarks 4.4.9 iv), p. 199 |
| [`LineCocycle.eulerClass`](ComplexGeometry/LineBundle/Euler/LineEulerClass.lean), the Euler class of the underlying oriented real plane bundle in the included TauCeti sources | $c_1(L)$ | On a connected, locally compact Hausdorff manifold with countable basis it is $-c_1(L)$ ([`firstChernLift_eq_neg_eulerClass_of_connected`](ComplexGeometry/LineBundle/Euler/UniversalChernSign.lean)) |
| `TauCeti.complexFundamentalClass`, from the same sources | $[C]$ | It is $-[C]$ (`curveFundamentalClass_eq_neg`). Its local boundary is clockwise |

`eulerClass` evaluated on `complexFundamentalClass` also gives $\deg L$ ([`eulerNumber_eq_degree`](ComplexGeometry/Curve/Euler/CurveEulerDegree.lean)). If only one of the two classes is replaced, the value is $-\deg L$, for example for `firstChern` on `complexFundamentalClass` ([`chernPeriods_complexFundamentalClass`](ComplexGeometry/Curve/Chern/PointChernEvaluation.lean)). Products of two classes of the same kind, such as intersection numbers on a surface, do not depend on the choice.

The curvature form [`Weight.form`](ComplexGeometry/LineBundle/Curvature/Closedness.lean) of a metric $e^{u}\lvert\cdot\rvert$ is $-2i\partial\bar\partial u$. It carries no factor $\tfrac1{2\pi}$, whereas D V (9.5) and H use $\tfrac{i}{2\pi}$ times the curvature for the first Chern class. Written as $e^{-\varphi}$ for the square of the norm, as in the included ANNS sources, the metric has $\varphi=-2u$ and $i\Theta=i\partial\bar\partial\varphi$ is the same form. If it is the fundamental form of a Kähler metric, then $[i\Theta,\Lambda]$ is multiplication by $p+q-n$ on forms of type $(p,q)$ with values in the bundle ([`bundleCurvatureOperator_eq_smul`](ComplexGeometry/Manifold/Hermitian/KodairaVanishing.lean)), as in D VII, proof of (3.3).

Forms with values in a line bundle have complex values in the preferred frame at each point ([`LineCocycle.formValue`](ComplexGeometry/Manifold/Hermitian/BundleLefschetz.lean)). On these values $\Lambda$ is the scalar operator `lefschetzAdjoint` (`formValue_bundleLefschetzAdjoint` in the same file), and the metric $e^{u}\lvert\cdot\rvert$ multiplies the scalar inner product by $e^{2u}$ (`Weight.bundlePointwiseInner_bundleMetric`). For the trivial line bundle with $u=0$ the pointwise inner products are the scalar ones (`bundlePointwiseInner_trivialWeight`). The adjoints on forms with values in a bundle are defined with the same volume $\omega^n/n!$ as the scalar ones. Accordingly the harmonic forms of this line bundle and, on a compact Hausdorff manifold, its $\bar\partial$-Laplacian are the scalar ones (`map_bundleHarmonicForms_trivialWeight`, `trivialFormEquiv_bundleLaplacian`).

A connection on a complex vector bundle is $d+\Gamma$ in a frame, its curvature is $\Omega=d\Gamma+\Gamma\wedge\Gamma$, and its Chern forms are the homogeneous parts of $\det(1+\tfrac{i}{2\pi}\Omega)$ ([`connectionChernForm`](hrr/ComplexGeometryHRR/ChernWeil/ConnectionChernClass.lean), in the optional package). The first one is $\tfrac{i}{2\pi}\operatorname{tr}\Omega$, as in H, Examples 4.4.8 i), p. 196. For the Chern connection of the metric above, $i\Omega$ is `Weight.form` and the first Chern form is $\tfrac1{2\pi}$ times it ([`connectionChernForm_lineChernConnection`](hrr/ComplexGeometryHRR/ChernWeil/LineConnection.lean)). On a compact connected complex manifold its periods are those of $c_1(L)$, with the sign of `LineCocycle.firstChern` ([`period_weight_form`](hrr/ComplexGeometryHRR/ChernWeil/LineClass.lean)).

## Differential forms and metrics

| Convention of the library | In the books | Translation |
|---|---|---|
| The $(1,1)$-form of a Hermitian metric with matrix $a$ is $\omega=i\sum a_{jk}\,dz_j\wedge d\bar z_k$ | The same in D III §1.D and B I §13. H uses $\tfrac i2\sum h_{ij}\,dz_i\wedge d\bar z_j$ | A matrix $h$ in H corresponds to $h/2$ here. For $a=\tfrac12I$ the covectors $dx_j$ and $dy_j$ are orthonormal and $\omega=\sum dx_j\wedge dy_j$ ([`standard_orthonormal`, `standard_form`](ComplexGeometry/Sheaf/Comparison/ANNS/Lefschetz/Commutator.lean)), so $\langle dz_j,dz_j\rangle=2$. For every metric the volume is $\omega^n/n!$ ([`density_eq_fundamentalForm_pow`](ComplexGeometry/Manifold/Hermitian/Pointwise.lean)). With this translation the metric, the volume, the norms and the adjoints agree. If the same matrix is used in both conventions, the two metrics differ by the factor 2, so norms and adjoints differ while the spaces of harmonic forms agree |
| [`formDolbeaultEquiv`](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/FormDolbeault.lean) compares $H^q(X,\Omega^p\otimes\mathcal F)$ with the cohomology of the complex of $(p,\bullet)$-forms itself | H 2.6.25 resolves $E\otimes\Omega^p$ by the same complex. D V, p. 268, identifies $(p,\bullet)$-forms with $(0,\bullet)$-forms with values in $\Omega^p\otimes E$ | If a $(p,q)$-form is rewritten as a $(0,q)$-form with coefficients $dz^I$, the operator $\bar\partial$ changes by $(-1)^p$. An identification commuting with $\bar\partial$ needs the factor $(-1)^{pq}$ in degree $q$ |
| Coefficients are written $\Omega^p\otimes\mathcal F$ | $\Omega^p_X\otimes E$ in D, $E\otimes\Omega^p_X$ in H | Exchange of the factors, without a sign |

## Cup products and Serre duality

| Convention of the library | In the books | Translation |
|---|---|---|
| Integration of forms sends $\varphi\wedge\psi$ to the singular cup product, without a sign ([`deRhamHom_wedge`](ComplexGeometry/Topology/Cohomology/DeRhamCup/Comparison.lean)). Here $(dx\wedge dy)(v,w)=dx(v)dy(w)-dx(w)dy(v)$, the cup product is $(a\cup b)(\sigma)=a(\sigma_{[0,\dots,k]})\,b(\sigma_{[k,\dots,k+l]})$, and the coboundary of $a$ is $a\circ\partial$ | Not compared with a book | A cup product or a coboundary defined with an extra sign changes the formula |
| [`moduleCup`](ComplexGeometry/Sheaf/Cohomology/Cup/Basic.lean) satisfies $\delta x\cup y=\delta(x\cup y)$ and $x\cup\delta y=(-1)^p\delta(x\cup y)$ for $x$ of degree $p$ | The same rules in D IV (8.5) and (8.5′) | None. The product by composition of extensions is $(-1)^{pq}$ times `moduleCup` |
| On a compact manifold the Dolbeault comparisons are $(-1)^{q(q+1)/2}$ times the composite of $q$ connecting maps ([`encodedEquiv_classOf`](ComplexGeometry/Sheaf/Comparison/ANNS/FormSheaf/Coefficients.lean)). For closed $v$ of type $(0,q)$ and $w$ of type $(k,\ell)$, the evaluation of the cup product of their classes is the class of $v\wedge w$, without a sign, when the evaluation of the coefficients is the contraction of holomorphic forms ([`encodedEquiv_cup`](ComplexGeometry/Sheaf/Comparison/ANNS/FormSheaf/Cup.lean)) | D IV (6.2) is the composite without the factor. For de Rham cohomology D multiplies it by $(-1)^{q(q-1)/2}$, and then cup products become wedge products (D IV (8.10)) | Multiply by $(-1)^{q(q+1)/2}$ in degree $q$. For $q=1$, the class of a $\bar\partial$-closed form of type $(p,1)$, for example $(0,1)$, is $-1$ times its image under the connecting map. With the composite itself, the product rule has the factor $(-1)^{q\ell}$ |
| [`topTrace`](ComplexGeometry/Sheaf/Duality/TopTrace.lean) integrates classes in $H^n(X,\Omega_X^n)$ on a compact Hausdorff complex manifold of dimension $n$, with the complex orientation | See the trace conventions for curves below | In linear coordinates $e$ on the model space, let $j_e$ evaluate top forms on the inverse image of the standard basis. By `topTrace_eq_canonicalTrace`, apply $H^n(j_e)$ to the class before using the trace on $H^n(X,K_X)$. At a fixed class $x$ of that line, `canonicalTrace_change` gives $\det(e\circ {e'}^{-1})\,T_{e'}(x)=T_e(x)$ where $T_e$ denotes `canonicalTrace E X e` |
| [`topPairing`](ComplexGeometry/Sheaf/Duality/TopPairing.lean) applies the trace on top forms to the cup product after evaluation. For fixed $x$, `topDualityEquiv` gives the functional sending $y$ to this value | [`topPairing_bundleDolbeault`](ComplexGeometry/Sheaf/Duality/BundleEvaluation.lean) integrates $v\wedge w$ in the order of the two inputs | Apply $H^\ell(j_e\otimes\mathrm{id})$ to the second class to use `serrePairing`. For a fixed canonical-line class, [`serrePairing_change`](ComplexGeometry/Sheaf/Duality/PairingCoordinates.lean) and `serreDualityEquiv_change` give the same determinant factor as for $T_e$ |
| [`serrePairing`](ComplexGeometry/Sheaf/Duality/Pairing.lean) is $\int_X v\wedge w$, with $v$ of type $(0,q)$ with values in the bundle on the left. It is the cup product, followed by evaluation and the trace, without a sign ([`serrePairing_eq_cup`](ComplexGeometry/Sheaf/Duality/Cup.lean)) | The same order in D VI (7.3) and H §4.1 | None |
| [`serreDualityEquiv`](ComplexGeometry/Sheaf/Duality/Bundle.lean), from $H^q(X,\mathcal F)$ to the dual of $H^{n-q}(X,K_X\otimes\mathcal F^\vee)$, integrates $w\wedge v$ | H 4.1.16 has the same direction | $(-1)^q$ times the isomorphism is the map given by `serrePairing` |

For a line bundle $L$ and a basis given by $e$, write $J_e^\ell$ for [`lineTopCohomologyEquiv`](ComplexGeometry/Sheaf/Duality/LineTopPairing.lean), from cohomology with coefficients $\Omega_X^n\otimes L^\vee$ to cohomology with coefficients $\mathcal{H}om(L,K_X)$. For $q+\ell=n$,

$$
\mathrm{topDualityEquiv}(x)(y)
=(-1)^q\,\mathrm{serreCohomologyEquiv}_e(x)(J_e^\ell y).
$$

For $q=n$, compose $J_e^0$ with the identification of degree zero with global sections. To evaluate `topCohomologyEquiv` on a section $s$, apply `topDualityEquiv` to the inverse image of $s$ and multiply by $(-1)^n$. If the canonical-valued input stays fixed, [change of coordinates](ComplexGeometry/Sheaf/Duality/LinePairingCoordinates.lean) contributes the same determinant as for the trace.

## Curves

| Convention of the library | In the books | Translation |
|---|---|---|
| [`LineCocycle.serreDuality`](ComplexGeometry/Curve/SerreDuality/Basic.lean) is an isomorphism from maps $L\to K_C$ to the dual of $H^1(C,L)$ | B II.6.1 pairs $H^1(\mathcal F)\otimes H^0(\mathcal F^\vee\otimes\omega_C)\to\mathbb C$ | Transpose of the pairing |
| [`LineCocycle.serreTrace`](ComplexGeometry/Curve/SerreDuality/Naturality.lean) on $H^1(C,K_C)$ is the residue. [`canonicalTrace`](ComplexGeometry/Sheaf/Duality/Trace.lean) is integration of forms of type $(1,1)$, without a power of $2\pi i$ | B II §5 defines the trace by integration | For the standard coordinate, `serreTrace` is $-\tfrac1{2\pi i}$ times `canonicalTrace`. For a linear coordinate $e$ the factor is $-\tfrac1{2\pi i\,e(1)}$ ([`canonicalTrace_eq_serreTrace`](ComplexGeometry/Curve/Residue/Trace/Residue.lean)). The minus sign is that of the Dolbeault comparison for $q=1$, stated in the table on cup products. On the Riemann sphere the form $-\bar\partial\rho\wedge dz/z$ has integral $2\pi i$. For the standard coordinate its class is minus the class of $dz/z$, which has residue trace one ([`topLogForm_class`](ComplexGeometry/Curve/Sphere/Residue/TopLogForm.lean)) |

### Compare the trace with residues

Let $C$ be a compact connected Hausdorff Riemann surface. Under [evaluation on $1$](ComplexGeometry/Curve/Residue/Trace/TopTrace.lean), the integral trace on $H^1(C,\Omega_C^1)$ is $-2\pi i$ times the residue trace on $H^1(C,K_C)$. In general, the trace on the canonical line in coordinates $e$ equals $-2\pi i\, e(1)$ times the residue trace. Here $e(1)$ denotes the single component `e 1 0`. The comparison below checks the direction of the determinant by applying the formula in two coordinate systems to the same class. Use the following imports in a separate file. Doubling the coordinate doubles the trace on that class.

```lean
module
import ComplexGeometry.Sheaf.Duality.CanonicalTraceCoordinates
import ComplexGeometry.Curve.Residue.Trace.Residue

open ComplexGeometry ComplexGeometry.SerreDuality ComplexGeometry.LineCocycle
open scoped Manifold ContDiff

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

example (e e' : ℂ ≃L[ℂ] (Fin 1 → ℂ)) (x : (canonicalLine ℂ M).cohomology 1) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      ((-(2 * Real.pi * Complex.I * e' 1 0)) • serreTrace M) x =
        ((-(2 * Real.pi * Complex.I * e 1 0)) • serreTrace M) x := by
  have h := canonicalTrace_change ℂ M e e' x
  rw [canonicalTrace_eq_serreTrace e, canonicalTrace_eq_serreTrace e'] at h
  exact h
```

## Surfaces

| Convention of the library | In the books | Translation |
|---|---|---|
| An [elliptic fibration](ComplexGeometry/Surface/Elliptic/Basic.lean) is a proper map with connected fibers whose regular fibers have genus one. Relative minimality is a separate hypothesis | B V, p. 200, assumes relative minimality unless otherwise stated | Add the hypothesis of relative minimality when quoting B, Chapter V |
| The number $d$ in the table of classes is `firstPluricanonicalDegree`, the first positive degree in which a pluricanonical section exists, computed on the given surface | B VI, Table 10, lists the order of the canonical bundle of the minimal surface | The two agree when the canonical bundle of the minimal model has finite order ([`MinimalModel.firstPluricanonicalDegree_eq_order`](ComplexGeometry/Surface/MinimalModel/CanonicalOrder.lean)) |
