# First steps with complex manifolds

After [building the library](README.md#getting-started), try [the Riemann sphere and its square](#the-riemann-sphere-and-its-square). Copy the [setup block](#set-up-the-manifold) and the two blocks from that section into `MyExample.lean`. Check the file with `lake env lean MyExample.lean`. You can also copy every Lean block on this page into one file in order. The examples use the core package. The core package includes [Riemann–Roch for line bundles on curves](#the-riemann-sphere-and-its-square), `LineCocycle.riemannRoch`. Hirzebruch–Riemann–Roch in every dimension and Noether’s formula on surfaces need `ComplexGeometryHRR` from the [optional package](hrr/README.md#use-the-theorem).

## Find a worked example

Start with the [manifold variables and imports](#set-up-the-manifold). The examples below use `E` for the model vector space, `X` for the manifold and `L` for a line bundle given by transition functions. The examples in the optional package have their own imports.

| Goal | Starting point |
|---|---|
| Use a Mathlib holomorphic line bundle | [Turn it into a line cocycle](#from-a-mathlib-line-bundle-to-its-cohomology) |
| Form $H^q(X,L)$ and prove it is finite-dimensional | [Sections and cohomology](#from-a-mathlib-line-bundle-to-its-cohomology) |
| Apply Serre duality to $L$ | [Duality and sections in degree zero](#recover-a-class-for-a-line-bundle) |
| Show that $H^q(X,K_X\otimes L)=0$ for a positive $L$ | [Kodaira vanishing](#vanishing-for-a-positive-line-bundle) |
| Pass from $c_1(L)$ to de Rham cohomology | [Integral first Chern classes](#compute-an-integral-first-chern-class) and, on a connected manifold, [a curvature representative](hrr/README.md#from-integral-classes-to-the-degree-of-a-line-bundle) in the optional package |
| Find Hodge numbers on a compact Kähler manifold | [Hodge decomposition and symmetry](#hodge-pieces-and-the-kähler-class) |
| Apply hard Lefschetz | [Cup powers of the Kähler class](#hard-lefschetz) |
| Compute a Riemann–Roch index from degree and genus | [A double point on the sphere](#the-riemann-sphere-and-its-square) |
| Construct the line bundle of a divisor | [Signed multiplicities on a curve](#from-a-divisor-on-a-curve-to-its-line-bundle) or [local defining equations](#describe-an-effective-divisor) |
| Use the canonical bundle and adjunction | [Top forms](#the-canonical-line-and-top-forms) and [self-intersection](#compute-a-self-intersection-by-adjunction) |
| Compare surface invariants | [Intersection numbers](#compute-an-intersection-number) and [Noether’s formula in the optional package](hrr/README.md#noethers-formula-on-a-surface) |
| Blow up a point | [The map and its exceptional curve](#blow-up-a-point) |
| Apply the Enriques–Kodaira classification | [A product of two spheres](#the-riemann-sphere-and-its-square) and [the ten classes](MainTheorems.md#ten-classes-of-compact-complex-surfaces) |

## Set up the manifold

Use `E` for the model vector space and `X` for the manifold. The complex dimension is `Module.finrank ℂ E`. The charted space and manifold assumptions are Mathlib classes. Use `Type` for both spaces because the sheaf and cohomology constructions here use universe level zero.

```lean
module
import ComplexGeometry
noncomputable section

open ComplexGeometry
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X]
```

For a smaller import, use the module corresponding to the example you need. For the index on the sphere, import the index, genus, Euler characteristic, and local frame modules. For a Mathlib vector bundle, import the sections module and add the finiteness and bundle-valued Dolbeault modules for the cohomology examples. For the Mathlib line bundle example, import both the line bundle and finiteness modules. In the examples on Mathlib vector bundles, bundle-valued classes, the index, Mathlib line bundles, and subsequent surfaces, `open scoped Manifold ContDiff` suffices.

| Topic | Module |
|---|---|
| Holomorphic one-forms and their exterior derivative | [ComplexGeometry.Sheaf.HolomorphicForm.DeRhamComparison](ComplexGeometry/Sheaf/HolomorphicForm/DeRhamComparison.lean) |
| Scalar Dolbeault cohomology | [ComplexGeometry.Manifold.Hermitian.Dolbeault](ComplexGeometry/Manifold/Hermitian/Dolbeault.lean) |
| Scalar harmonic representatives, Hodge pieces, and Hodge numbers | [ComplexGeometry.Manifold.Hermitian.Hodge](ComplexGeometry/Manifold/Hermitian/Hodge.lean) |
| Choosing a metric on the trivial line | [ComplexGeometry.Manifold.Hermitian.ScalarHarmonic](ComplexGeometry/Manifold/Hermitian/ScalarHarmonic.lean) |
| Integral first Chern classes and periods | [ComplexGeometry.LineBundle.Chern.Comparison](ComplexGeometry/LineBundle/Chern/Comparison.lean), [ComplexGeometry.Curve.Chern.PointChernEvaluation](ComplexGeometry/Curve/Chern/PointChernEvaluation.lean), [ComplexGeometry.Curve.Sphere.LineBundle.Picard](ComplexGeometry/Curve/Sphere/LineBundle/Picard.lean), [ComplexGeometry.LineBundle.Chern.OneOneClass](ComplexGeometry/LineBundle/Chern/OneOneClass.lean), and [ComplexGeometry.Topology.Cohomology.Linear.CohomologyLinearMap](ComplexGeometry/Topology/Cohomology/Linear/CohomologyLinearMap.lean) |
| Integral classes of type $(1,1)$ | [ComplexGeometry.LineBundle.Chern.OneOneClass](ComplexGeometry/LineBundle/Chern/OneOneClass.lean) |
| Hard Lefschetz | [ComplexGeometry.Manifold.Hermitian.HardLefschetz](ComplexGeometry/Manifold/Hermitian/HardLefschetz.lean) |
| Cup products and intersection numbers | [ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection](ComplexGeometry/Surface/Intersection/Cycle/ProperIntersection.lean) and [ComplexGeometry.Surface.Orientation.ProductPeriod](ComplexGeometry/Surface/Orientation/ProductPeriod.lean) |
| Hodge index theorem | [ComplexGeometry.Surface.Intersection.HodgeIndex.Index](ComplexGeometry/Surface/Intersection/HodgeIndex/Index.lean) |
| From a Mathlib vector bundle to its sheaf | [ComplexGeometry.Sheaf.Bundle.Sections](ComplexGeometry/Sheaf/Bundle/Sections.lean) |
| Local frames of fixed rank | [ComplexGeometry.Sheaf.Module.Rank.LocalFrameComparison](ComplexGeometry/Sheaf/Module/Rank/LocalFrameComparison.lean) |
| Cohomology of locally free sheaves | [ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Dolbeault.lean) |
| Bundle-valued forms, classes, and the comparison at $p=0$ | [ComplexGeometry.Sheaf.Dolbeault.Bundle](ComplexGeometry/Sheaf/Dolbeault/Bundle.lean) |
| Bundle-valued classes in any bidegree | [ComplexGeometry.Sheaf.Dolbeault.BundleComparison](ComplexGeometry/Sheaf/Dolbeault/BundleComparison.lean) |
| Harmonic representatives for bundles | [ComplexGeometry.Manifold.Hermitian.BundleHarmonic](ComplexGeometry/Manifold/Hermitian/BundleHarmonic.lean) |
| Orthogonal decomposition for bundles | [ComplexGeometry.Manifold.Hermitian.Bundle](ComplexGeometry/Manifold/Hermitian/Bundle.lean) |
| Dolbeault operator index and its finite sum | [ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Index](ComplexGeometry/Sheaf/Comparison/ANNS/Bundle/Index.lean) and [ComplexGeometry.Sheaf.Dolbeault.Bundle](ComplexGeometry/Sheaf/Dolbeault/Bundle.lean) |
| Small models and the sphere criterion | [ComplexGeometry.Manifold.Chart.SmallModel](ComplexGeometry/Manifold/Chart/SmallModel.lean), [ComplexGeometry.Curve.Topology.CurveBetti](ComplexGeometry/Curve/Topology/CurveBetti.lean) |
| Genus of the sphere | [ComplexGeometry.Curve.Topology.CurveBetti](ComplexGeometry/Curve/Topology/CurveBetti.lean) |
| Euler characteristic of a curve | [ComplexGeometry.Curve.Degree.CurveEulerChar](ComplexGeometry/Curve/Degree/CurveEulerChar.lean) |
| Local frames of a line bundle | [ComplexGeometry.LineBundle.Sheaf.LocalFrames](ComplexGeometry/LineBundle/Sheaf/LocalFrames.lean) |
| A line bundle given by Mathlib data | [ComplexGeometry.LineBundle.Section.OfBundle](ComplexGeometry/LineBundle/Section/OfBundle.lean) |
| Comparing the section sheaves and cohomology of a line bundle | [ComplexGeometry.LineBundle.Section.BundleComparison](ComplexGeometry/LineBundle/Section/BundleComparison.lean) |
| Recovering the total space of a line bundle | [ComplexGeometry.LineBundle.Section.TotalSpaceComparison](ComplexGeometry/LineBundle/Section/TotalSpaceComparison.lean) |
| Tensor products and duals of the sheaves of line bundle sections | [ComplexGeometry.LineBundle.Section.BundleOperations](ComplexGeometry/LineBundle/Section/BundleOperations.lean) |
| Pulling back a Mathlib line bundle | [ComplexGeometry.LineBundle.Section.BundlePullback](ComplexGeometry/LineBundle/Section/BundlePullback.lean) |
| Finiteness of sheaf cohomology | [ComplexGeometry.Sheaf.Coherent.CartanSerre](ComplexGeometry/Sheaf/Coherent/CartanSerre.lean) |
| Vanishing for positive line bundles | [ComplexGeometry.Manifold.Hermitian.KodairaVanishing](ComplexGeometry/Manifold/Hermitian/KodairaVanishing.lean) and, on the sphere, [ComplexGeometry.Curve.Sphere.LineBundle.FubiniStudy](ComplexGeometry/Curve/Sphere/LineBundle/FubiniStudy.lean) |
| Recognizing an elliptic fibration | [ComplexGeometry.Surface.Elliptic.RegularFiber](ComplexGeometry/Surface/Elliptic/RegularFiber.lean) |
| Kodaira fiber types | [ComplexGeometry.Surface.Elliptic.FiberClassification](ComplexGeometry/Surface/Elliptic/FiberClassification.lean) |
| Rational ruled surfaces | [ComplexGeometry.Surface.Ruled.Rational.RationalRuling](ComplexGeometry/Surface/Ruled/Rational/RationalRuling.lean) |
| The twelfth plurigenus | [ComplexGeometry.Surface.Elliptic.KodairaDimension.TwelfthPower](ComplexGeometry/Surface/Elliptic/KodairaDimension/TwelfthPower.lean) |
| Kodaira surfaces | [ComplexGeometry.Surface.Classification.EnriquesKodaira](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) |
| Euler numbers and point contractions | [ComplexGeometry.Surface.MinimalModel.NoetherTransfer](ComplexGeometry/Surface/MinimalModel/NoetherTransfer.lean) |
| Descending sections to a curve | [ComplexGeometry.Fibration.DirectImage.CurveDirectImage](ComplexGeometry/Fibration/DirectImage/CurveDirectImage.lean) |
| Vanishing on regular fibers | [ComplexGeometry.Fibration.BaseChange.RegularSectionJump](ComplexGeometry/Fibration/BaseChange/RegularSectionJump.lean) |
| Effective divisors and arithmetic adjunction | [ComplexGeometry.Divisor.Equation.Section](ComplexGeometry/Divisor/Equation/Section.lean) and [ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction](ComplexGeometry/Surface/Adjunction/ArithmeticAdjunction.lean) |
| Divisors and line bundles on curves | [ComplexGeometry.Curve.Point.Divisor](ComplexGeometry/Curve/Point/Divisor.lean), [ComplexGeometry.Curve.Degree.Basic](ComplexGeometry/Curve/Degree/Basic.lean), [ComplexGeometry.Curve.Divisor.Section.DivisorSheafEquiv](ComplexGeometry/Curve/Divisor/Section/DivisorSheafEquiv.lean), [ComplexGeometry.Curve.Divisor.Section.EffectiveOperations](ComplexGeometry/Curve/Divisor/Section/EffectiveOperations.lean), and [ComplexGeometry.Curve.Divisor.Section.DenseComparison](ComplexGeometry/Curve/Divisor/Section/DenseComparison.lean) |
| Riemann–Roch on the sphere and classification of its square | [ComplexGeometry.Curve.RiemannRoch.Basic](ComplexGeometry/Curve/RiemannRoch/Basic.lean), [ComplexGeometry.Curve.Topology.CurveBetti](ComplexGeometry/Curve/Topology/CurveBetti.lean), [ComplexGeometry.Manifold.FiberBundle.ProductBundle](ComplexGeometry/Manifold/FiberBundle/ProductBundle.lean), [ComplexGeometry.Surface.Ruled.Rational.RationalRuling](ComplexGeometry/Surface/Ruled/Rational/RationalRuling.lean), [ComplexGeometry.Surface.Classification.Table.NegativeBetti](ComplexGeometry/Surface/Classification/Table/NegativeBetti.lean), and [ComplexGeometry.Surface.Classification.EnriquesKodaira](ComplexGeometry/Surface/Classification/EnriquesKodaira.lean) |
| Smooth hypersurfaces and their divisor lines | [ComplexGeometry.Divisor.Hypersurface.Adjunction](ComplexGeometry/Divisor/Hypersurface/Adjunction.lean) |
| Self-intersection and genus | [ComplexGeometry.Surface.Adjunction.AdjunctionGenus](ComplexGeometry/Surface/Adjunction/AdjunctionGenus.lean) |
| Local order of contact | [ComplexGeometry.Surface.Intersection.Local.LocalIntersection](ComplexGeometry/Surface/Intersection/Local/LocalIntersection.lean) |
| Blow up a point | [ComplexGeometry.Surface.Blowup.AtPoint](ComplexGeometry/Surface/Blowup/AtPoint.lean), [ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti](ComplexGeometry/Surface/MinimalModel/Sequence/PointBlowdownBetti.lean), [ComplexGeometry.Surface.MinimalModel.CanonicalSquare](ComplexGeometry/Surface/MinimalModel/CanonicalSquare.lean) |
| The canonical line and top forms | [ComplexGeometry.LineBundle.Canonical.HolomorphicOpenCanonical](ComplexGeometry/LineBundle/Canonical/HolomorphicOpenCanonical.lean), [ComplexGeometry.LineBundle.Canonical.Jacobian](ComplexGeometry/LineBundle/Canonical/Jacobian.lean), [ComplexGeometry.LineBundle.Sheaf.LocallyFree](ComplexGeometry/LineBundle/Sheaf/LocallyFree.lean), [ComplexGeometry.Sheaf.HolomorphicForm.CanonicalCoefficients](ComplexGeometry/Sheaf/HolomorphicForm/CanonicalCoefficients.lean), and [ComplexGeometry.Sheaf.HolomorphicForm.TopBasisChange](ComplexGeometry/Sheaf/HolomorphicForm/TopBasisChange.lean) |
| Integrate a top-degree class | [ComplexGeometry.Sheaf.Duality.TopTrace](ComplexGeometry/Sheaf/Duality/TopTrace.lean) |
| Pair classes of complementary degrees | [ComplexGeometry.Sheaf.Duality.TopPairing](ComplexGeometry/Sheaf/Duality/TopPairing.lean) |
| Evaluate the pairing on forms | [ComplexGeometry.Sheaf.Duality.BundleEvaluation](ComplexGeometry/Sheaf/Duality/BundleEvaluation.lean) |
| Recover a class for a line bundle | [ComplexGeometry.Sheaf.Duality.LineTopPairing](ComplexGeometry/Sheaf/Duality/LineTopPairing.lean) |
| Dolbeault and residue examples on the sphere | [ComplexGeometry.Curve.Sphere.Residue.TopLogForm](ComplexGeometry/Curve/Sphere/Residue/TopLogForm.lean) |

The Hodge module reexports the Dolbeault module. A file starting with `module` sees the declarations provided by its imports and their public imports. A file without `module` can also see implementation details.

## Apply a theorem stated in `Type`

Some sheaf constructions take a manifold in `Type`. When your manifold lives in a larger universe, a finite-dimensional model and $\sigma$-compactness let you work with a biholomorphic copy in `Type`. The model and the space may start in different universes. For the first Betti number there is a comparison across universes.

```lean
section
universe u v
variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [FiniteDimensional ℂ P] {Y : Type v} [TopologicalSpace Y]
  [ChartedSpace P Y] [IsManifold 𝓘(ℂ, P) ∞ Y] [SigmaCompactSpace Y]

example : SmallManifoldModel P Y (Fin (Module.finrank ℂ P) → ℂ) :=
  standardSmallManifoldModel

example {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (hd : Module.finrank ℂ P = Module.finrank ℂ F) :
    SmallManifoldModel P Y F :=
  smallManifoldModel hd

example {D : Type v} [TopologicalSpace D] [ChartedSpace ℂ D]
    [CompactSpace D] [T2Space D] (A B : SmallManifoldModel ℂ D ℂ) :
    curveGenus A.carrier = curveGenus B.carrier := by
  let := A.compactSpace
  let := A.t2Space
  let := B.compactSpace
  let := B.t2Space
  have h := firstBettiNumber_eq_of_homeomorph A.carrier ⟨(A.comparison B).toHomeomorph⟩
  rw [firstBettiNumber_eq_two_mul_curveGenus A.carrier,
      firstBettiNumber_eq_two_mul_curveGenus B.carrier] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ENat.natCast_inj.mp h)

open scoped RiemannSphere in
example (C : Type v) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C] [T2Space C] [ConnectedSpace C]
    (h : firstBettiNumber C = 0) : Nonempty (C ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere) :=
  (firstBettiNumber_eq_zero_iff_sphere C).mp h
end
```

For `A : SmallManifoldModel P Y F`, the space `A.carrier` belongs to `Type` and `A.equiv` maps it biholomorphically to `Y`. When `P` is already in `Type`, take `F` to be `P` and use `rfl` for `hd`. Use `A.compactSpace`, `A.t2Space` or `A.connectedSpace` to supply the corresponding hypothesis on the small copy.

The two small copies have the same genus because each has first Betti number twice its genus. This argument allows disconnected curves. The last example uses the sphere criterion directly on `C`. It transfers the first Betti number and composes the biholomorphisms. Other quantities, such as the cohomology of a given sheaf, need their own comparison.

## Differentiate a holomorphic one-form

Use `HolomorphicForm.sections E 1 U` for the holomorphic one-forms on an open set $U$ and `HolomorphicForm.moduleSheaf E X 1` for the sheaf $\Omega_X^1$. If you have a section of `HolomorphicDeRham.cotangent E X` expressed as covectors, use `oneSectionsEquiv U`. Its inverse reads a one-form as a covector at each point.

```lean
section
open HolomorphicForm TopologicalSpace

variable {U V : Opens X} (s : HolomorphicDeRham.sections E U)

example (x : U) (v : Fin 1 → E) :
    (oneSectionsEquiv U s).val x v = s.val x (v 0) :=
  oneSectionsEquiv_apply U s x v

example (t : HolomorphicForm.sections E 1 U) (x : U) (v : E) :
    ((oneSectionsEquiv U).symm t).val x v = t.val x (fun _ ↦ v) :=
  oneSectionsEquiv_symm_apply U t x v

example : (oneSectionsEquiv U).symm (oneSectionsEquiv U s) = s :=
  (oneSectionsEquiv U).symm_apply_apply s

example (a : HolomorphicFunction E U) :
    oneSectionsEquiv U (a • s) = a • oneSectionsEquiv U s :=
  map_smul (oneSectionsEquiv U) a s

example (a : HolomorphicFunction E U) :
    derivative (zeroSectionsEquiv U a) = oneSectionsEquiv U (HolomorphicDeRham.gradient a) :=
  derivative_zeroSections a

example (i : V ≤ U) (t : HolomorphicForm.sections E 1 U) :
    derivative (HolomorphicForm.restrict i t) = HolomorphicForm.restrict i (derivative t) :=
  derivative_restrict i t

example (t : HolomorphicForm.sections E 1 U) : derivative (derivative t) = 0 :=
  derivative_derivative t

example (e : Module.Basis (Fin 2) ℂ E) :
    topSectionsEquiv e U (derivative (oneSectionsEquiv U s)) =
      HolomorphicDeRham.exteriorSection e s :=
  derivative_oneSections e s
end
```

The change of description respects multiplication by holomorphic functions. The exterior derivative is $\mathbb C$-linear and gives a map of additive sheaves. On a surface, the last example evaluates the resulting two-form on the ordered basis `e` for comparison with the canonical line. The derivative itself requires no basis, compactness or separation hypothesis.

## From a closed form to sheaf cohomology

For a compact Hausdorff complex manifold, `typedDolbeaultEquiv E X p q` identifies the quotient of $\bar\partial$-closed smooth $(p,q)$-forms by $\bar\partial$-exact forms with $H^q(X,\Omega_X^p)$. The map takes no metric or choice of coordinates. The operator is `HermitianMetric.typedDelBar E X p q` and its kernel is `typedDolbeaultCycles E X p q`.

```lean
example (p q : ℕ) (φ : typedDolbeaultCycles E X p q) :
    typedDolbeaultEquiv E X p q (typedDolbeaultClassOf E X p q φ) =
      typedDolbeaultClass E X p q φ :=
  typedDolbeaultEquiv_class φ

example (p q : ℕ) (φ : FormComparison.typedForms E X p q)
    (hφ : HermitianMetric.typedDelBar E X p q φ = 0) :
    typedDolbeaultCycles E X p q :=
  ⟨φ, hφ⟩

example (p : ℕ) (φ : FormComparison.typedForms E X p 0)
    (hφ : HermitianMetric.typedDelBar E X p 0 φ = 0) :
    typedDolbeaultEquiv E X p 0
        (typedDolbeaultClassOf E X p 0 ⟨φ, hφ⟩) =
      typedDolbeaultClass E X p 0 ⟨φ, hφ⟩ :=
  typedDolbeaultEquiv_class ⟨φ, hφ⟩

example (p : ℕ) : typedDolbeaultBoundaries E X p 0 = ⊥ :=
  typedDolbeaultBoundaries_zero
```

To apply the formula to a form and a proof of closedness, use `⟨φ, hφ⟩` as in the degree-zero example. Use `typedDolbeaultClassOf` for the quotient class and `typedDolbeaultClass` for the corresponding sheaf cohomology class. In degree zero there are no incoming boundaries. Here is the comparison in bidegree $(1,0)$ on the Riemann sphere.

```lean
open scoped RiemannSphere in
example : typedDolbeaultCohomology ℂ RiemannSphere 1 0 ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf ℂ RiemannSphere 1) 0 :=
  typedDolbeaultEquiv ℂ RiemannSphere 1 0
```

## Find a harmonic representative

Fix a Hermitian metric `g` on the compact Hausdorff complex manifold $X$. The inverse of `g.harmonicDolbeaultEquiv p q` takes a class in $H^q(X,\Omega_X^p)$ to its harmonic representative. Taking the Dolbeault class recovers the input. For uniqueness with this metric, use `g.existsUnique_harmonicDolbeault p q u`. This works without a Kähler assumption.

```lean
example (g : HermitianMetric E X) (p q : ℕ)
    (u : moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) :
    g.harmonicForms p q :=
  (g.harmonicDolbeaultEquiv p q).symm u

example (g : HermitianMetric E X) (p q : ℕ)
    (u : moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) :
    ∃ η : g.harmonicForms p q,
      typedDolbeaultClass E X p q ⟨η.val, g.typedDelBar_of_harmonic η.property⟩ = u := by
  let f := g.harmonicDolbeaultEquiv p q
  exact ⟨f.symm u, (g.harmonicDolbeaultEquiv_apply p q (f.symm u)).symm.trans
    (f.apply_symm_apply u)⟩
```

Here the trivial line has the constant metric. A different Hermitian metric `h` on the line can change the representative. Use `g.scalarMetricComparison` to find the corresponding representative and `g.scalarLineCycle` to read it as a closed form. The cohomology class stays the same.

```lean
example (g : HermitianMetric E X) (p q : ℕ) :
    g.scalarLineHarmonicForms (HermitianMetric.constantMetric E X) p q =
      g.harmonicForms p q :=
  g.scalarLineHarmonicForms_constant p q

example (g : HermitianMetric E X) (h : HermitianMetric.ScalarLineMetric E X)
    (p q : ℕ) (η : g.scalarLineHarmonicForms h p q) :
    FormComparison.typedForms E X p q :=
  η.val

example (g : HermitianMetric E X) (h : HermitianMetric.ScalarLineMetric E X)
    (p q : ℕ) (η : g.harmonicForms p q) :
    typedDolbeaultClass E X p q
      (g.scalarLineCycle h p q (g.scalarMetricComparison h p q η)) =
        g.harmonicDolbeaultEquiv p q η := by
  rw [← g.scalarLineHarmonicEquiv_apply, g.scalarMetricComparison_apply]
```

## Hodge pieces and the Kähler class

`hodgePiece E X k p q` is a complex subspace of `ComplexDeRham E X k`. It vanishes unless $p+q=k$. To compare it with sheaf cohomology, give a proof that a Kähler metric exists. If a metric `g` and `hg : g.IsKahler` are already available, use `⟨g, hg⟩` for that proof.

```lean
example (k p q : ℕ) (h : p + q ≠ k) : hodgePiece E X k p q = ⊥ :=
  hodgePiece_eq_bot_of_ne h

example (p q : ℕ) :
    hodgeNumber E X p q =
      Module.finrank ℂ (moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) := rfl

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) (p q : ℕ) :
    hodgePiece E X (p + q) p q ≃ₗ[ℂ]
      moduleCohomology (HolomorphicForm.moduleSheaf E X p) q :=
  hodgePieceEquiv hK

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) (k : ℕ) :
    DirectSum.IsInternal
      fun pq : Finset.antidiagonal k ↦ hodgePiece E X k pq.val.1 pq.val.2 :=
  hodge_decomposition hK k

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) (p q : ℕ) :
    hodgeNumber E X p q = hodgeNumber E X q p :=
  hodgeNumber_symm hK p q

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) (k : ℕ) :
    bettiNumber X k =
      ((∑ pq ∈ Finset.antidiagonal k, hodgeNumber E X pq.1 pq.2 : ℕ) : ENat) :=
  bettiNumber_eq_sum_hodgeNumber hK k

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) :
    firstBettiNumber X = ((2 * hodgeNumber E X 0 1 : ℕ) : ENat) := by
  rw [hodgeNumber_zero_left, firstBettiNumber_eq_twice_irregularity hK]
```

The proof `hK` already determines the model and the manifold, so these theorems need no named arguments. For example, `hodgeNumber_symm hK 2 0` is $h^{2,0}=h^{0,2}$.

The last two examples sum the Hodge numbers in a fixed degree and specialize the result to $b_1=2h^{0,1}$. Betti numbers take values in `ENat`, so the formulas cast the sum of natural numbers after computing it.

To recover a component of a de Rham class, apply the inverse of `hodgeEquiv` and evaluate at an index in the antidiagonal. For a total degree written as a numeral, specify the bidegree explicitly so that Lean need not infer the summands from their sum.

```lean
example (hK : ∃ g : HermitianMetric E X, g.IsKahler) (a : ComplexDeRham E X 2) :
    hodgePiece E X 2 1 1 :=
  (hodgeEquiv hK 2).symm a ⟨(1, 1), Finset.mem_antidiagonal.mpr rfl⟩

example (hK : ∃ g : HermitianMetric E X, g.IsKahler) :
    hodgePiece E X 2 1 1 ≃ₗ[ℂ]
      moduleCohomology (HolomorphicForm.moduleSheaf E X 1) 1 :=
  hodgePieceEquiv (p := 1) (q := 1) hK
```

## Compute an integral first Chern class

Use `Singular.IntegralCohomology X k` for $H^k(X,\mathbb Z)$ and `L.firstChernLift` for $c_1(L)$. The equivalence `Singular.integralCohomologyEquiv X k` takes a class to the quotient of cocycles by coboundaries. The image of `L.firstChernLift` is `L.firstChern`. This comparison keeps the integral coefficients, including torsion. The image `integralDeRhamClass E L.firstChernLift` retains the periods over $\mathbb C$ and sends torsion to zero. For a connected compact manifold, the [curvature formula](hrr/README.md#from-integral-classes-to-the-degree-of-a-line-bundle) in the optional package gives a differential form representing this class.

The cohomology comparison and Mathlib’s evaluation maps use two constructions of the integer scalar action. Use `integralEvaluationEquiv X k` for evaluation and pullback with the default action. It keeps the coefficients integral.

```lean
section
open Singular

variable {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)

example : (integralCohomologyEquiv X 2).symm L.firstChern = L.firstChernLift := rfl

example : integralCohomologyEquiv X 2 L.firstChernLift = L.firstChern :=
  L.integralCohomologyEquiv_firstChernLift

example : (L.tensor K).firstChernLift = L.firstChernLift + K.firstChernLift :=
  L.firstChernLift_tensor K

example {f : X → X} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) :
    integralEvaluationEquiv X 2 (L.pullback hf).firstChernLift =
      TopCat.singularCohomologyMap (TopCat.ofHom (⟨f, hf.continuous⟩ : C(X, X))) 2
        (integralEvaluationEquiv X 2 L.firstChernLift) := by
  have h := congrArg (integralEvaluationEquiv X 2) (L.firstChernLift_pullback hf)
  exact h.trans (integralEvaluationEquiv_pullback 2 ⟨f, hf.continuous⟩ L.firstChernLift)

example (z : IntegralHomology X 2) :
    (((TopCat.of X).singularKronecker ℤ 2
      (integralEvaluationEquiv X 2 L.firstChernLift)).hom z).down = L.chernPeriods z := by
  rw [singularKronecker_integralEvaluationEquiv]
  exact L.kronecker_firstChernLift z

example (z : IntegralHomology X 2) :
    complexDeRhamPeriodEquiv E X 2 (integralDeRhamClass E L.firstChernLift) z =
      (L.chernPeriods z : ℂ) := by
  simpa only [singularKronecker_integralEvaluationEquiv, L.kronecker_firstChernLift,
    LineCocycle.chernPeriods] using period_integralDeRhamClass (E := E) L.firstChernLift z

open TauCeti RiemannSphere
open scoped ComplexGeometry.RiemannSphere

example : hyperplane.chernPeriods (curveFundamentalClass RiemannSphere) = 1 := by
  rw [LineCocycle.chernPeriods_curveFundamentalClass, degree_hyperplane]
end
```

On a compact connected complex curve $C$, `L.chernPeriods (curveFundamentalClass C)` is the degree of $L$. The class `TauCeti.complexFundamentalClass C` has the opposite sign in complex dimension one. The [orientation conventions](Conventions.md) explain both signs.

## From an integral class to a line bundle

For an integral class `a` of degree two, `integralDeRhamClass E a` is the complex de Rham class with the same periods. If this class has a closed representative of type $(1,1)$, the Lefschetz theorem gives a holomorphic line bundle with first Chern class `a`. No Kähler metric is needed. In the second example, a positive integer annihilates `a`. Its image over $\mathbb C$ is zero, so it satisfies the type condition. The resulting line bundle has the original **integral** class `a`.

```lean
example (a : Singular.IntegralCohomology X 2)
    (h : integralDeRhamClass E a ∈ hodgePiece E X 2 1 1) :
    ∃ L : LineCocycle E X X, L.firstChernLift = a :=
  lefschetz_one_one a h

example (a : Singular.IntegralCohomology X 2) {m : ℕ} (hm : m ≠ 0) (ha : m • a = 0) :
    ∃ L : LineCocycle E X X, L.firstChernLift = a := by
  let P : Singular.IntegralCohomology X 2 →+ ComplexDeRham E X 2 :=
    AddMonoidHom.mk' (integralDeRhamClass E) (integralDeRhamClass_add (E := E))
  have h : (m : ℂ) • P a = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ha, map_zero]
  have hz : integralDeRhamClass E a = 0 :=
    (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm)
  apply lefschetz_one_one a
  rw [hz]
  exact Submodule.zero_mem _
```

In these examples compactness and the Hausdorff property give Lean the paracompactness instance needed to write `L.firstChernLift`. The theorem itself also applies to a Hausdorff space with `[SigmaCompactSpace X]`. In that setting use `obtain ⟨L, hL⟩ := lefschetz_one_one a h` in your proof. To write `L.firstChernLift` explicitly inside the proof, first add `have : ParacompactSpace X := paracompactSpace_of_sigmaCompact_complexManifold E`.

## Hard Lefschetz

On a σ-compact Hausdorff complex manifold with a finite-dimensional model, `classLefschetz c` multiplies on the right by any degree-two class `c`. Hard Lefschetz uses a compact Kähler manifold and the particular class `hg.kahlerClass`. With $n=\dim_{\mathbb C} E$ and $k\le n$, Lean writes the target degree as `k + 2 * (n - k)`. To express it as `2 * n - k`, use the arithmetic identity below.

```lean
example {g : HermitianMetric E X} (hg : g.IsKahler) {k : ℕ}
    (hk : k ≤ Module.finrank ℂ E) :
    Function.Bijective (Lefschetz.iterate (classLefschetz hg.kahlerClass)
      k (Module.finrank ℂ E - k)) :=
  hard_lefschetz hg hk

example {n k : ℕ} (hk : k ≤ n) : k + 2 * (n - k) = 2 * n - k := by omega
```

On a surface the map in degree one takes values in degree three. Rewrite the number of iterations in the theorem before using the result. For $k=0$, use `simp only [Nat.sub_zero] at h` before rewriting the dimension in `h`.

```lean
example {g : HermitianMetric E X} (hg : g.IsKahler)
    (hn : Module.finrank ℂ E = 2) :
    Function.Bijective (Lefschetz.iterate (classLefschetz hg.kahlerClass) 1 1 :
      ComplexDeRham E X 1 →ₗ[ℂ] ComplexDeRham E X 3) := by
  have h := hard_lefschetz hg (k := 1) (by omega)
  have hr : Module.finrank ℂ E - 1 = 1 := by omega
  rw [hr] at h
  exact h
```

## Compute an intersection number

On a compact Hausdorff complex surface, `L.intersectionNumber d K` pairs two integral Euler classes using the complex orientation. Tensor products add in either argument, even on a disconnected surface. For sections $s,t$ with finitely many common zeros, the sum below includes the local multiplicities. The first section must be nonzero on a dense set.

```lean
section
open Singular TauCeti SurfaceAnalysis.Pointwise

variable (d : Module.finrank ℂ E = 2)
variable {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)

example {p q n : ℕ} (h : p + q = n) (a : IntegralCohomology X p)
    (b : IntegralCohomology X q) (r s : ℝ) :=
  cup_toRealValues X p q n h (integralEvaluationEquiv X p a)
    (integralEvaluationEquiv X q b) r s

example (m : ℤ) :
    (L.power m).intersectionNumber d K = m * L.intersectionNumber d K :=
  L.intersectionNumber_power_left d K m

example {s : L.sections} {t : K.sections} (hs : Dense {x | s.val x ≠ 0})
    (hf : (LineCocycle.commonZeros s t).Finite) :
    L.intersectionNumber d K =
      ∑ x ∈ hf.toFinset, (LineCocycle.localIntersection s t x : ℤ) :=
  LineCocycle.intersectionNumber_eq_sum_commonZeros d hs hf

example [ConnectedSpace X] :
    L.intersectionNumber d K = surfaceIntersectionForm X d
      (integralEvaluationEquiv X 2 L.firstChernLift)
      (integralEvaluationEquiv X 2 K.firstChernLift) :=
  L.intersectionNumber_eq_chern d K

example [ConnectedSpace X] (σ τ : closedForms 𝓘(ℝ, E) X 2) :
    surfaceRealIntersectionForm X d
      (deRhamRestriction E 2 (realDeRhamClass E X 2 σ))
      (deRhamRestriction E 2 (realDeRhamClass E X 2 τ)) =
      integrated X d σ.val τ.val :=
  surfaceRealIntersectionForm_eq_integrated d σ τ

example [ConnectedSpace X]
    (σ τ : closedForms 𝓘(ℝ, E) X 2)
    (hs : ∀ z, deRhamPeriodEquiv E X 2 (realDeRhamClass E X 2 σ) z = (L.chernPeriods z : ℝ))
    (ht : ∀ z, deRhamPeriodEquiv E X 2 (realDeRhamClass E X 2 τ) z = (K.chernPeriods z : ℝ)) :
    integrated X d σ.val τ.val = (L.intersectionNumber d K : ℝ) := by
  rw [← deRhamIntersectionForm_realDeRhamClass d σ τ]
  exact period_product_eq_intersectionNumber d L K _ _ hs ht
end
```

The first example converts integral classes of degrees $p$ and $q$ to real coefficients with weights $r$ and $s$. Their cup product has weight $rs$. Set both weights to $1$ for the usual change of coefficients. Applying `cup_toRealValues` directly lets Lean infer the integer action in the product.

On a connected surface, `integralEvaluationEquiv` transports the two first Chern classes to the integer action used for the cup product. Each transported class is the negative of the Euler class in the library's convention, so the two signs cancel. For closed real two-forms, use [`realDeRhamClass`](ComplexGeometry/Manifold/OneForm/Cohomology/RealDeRhamClass.lean) to take their de Rham classes, then use `deRhamRestriction` to evaluate them on integral chains. Two closed forms give the same class exactly when their difference is exact. The pairing is $\int_X \sigma\wedge\tau$. If the two forms have the respective first Chern periods, the last example identifies that integral with the intersection number.

## Hodge index theorem

On a compact connected Hausdorff Kähler surface, the intersection form on the real classes of type $(1,1)$ has one positive direction. To read off the positive index, supply a proof that a Kähler metric exists and take the first part of `hodge_index`.

```lean
example [ConnectedSpace X] (hE : Module.finrank ℂ E = 2)
    (hK : ∃ g : HermitianMetric E X, g.IsKahler) :
    sigPos (oneOneIntersectionForm X hE).toQuadraticMap = 1 :=
  (hodge_index hE hK).1
```

## From a Mathlib vector bundle to its sheaf of sections

Suppose `V` is a holomorphic vector bundle with model fiber `F`. For an open set $U$ in the base, a section assigns each $x\in U$ a value in $V_x$ and defines a holomorphic map to the total space. The sheaf of these sections is an $\mathcal O_X$-module. When `F` is finite-dimensional, `BundleSections.hasLocalFrames` gives local frames of rank $\dim_{\mathbb C} F$ from the bundle structure.

```lean
section
open Bundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

example (U : TopologicalSpace.Opens X) (s : HolomorphicModule.onOpen
    (BundleSections.moduleSheaf E F V) U) (x : U) : V x.val :=
  (BundleSections.onOpenEquiv E F V U s).val x

example : moduleCohomology (BundleSections.moduleSheaf E F V) 0 ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) F ∞ V :=
  BundleSections.cohomologyZero E F V

variable [FiniteDimensional ℂ F]

example : HolomorphicModule.HasLocalFrames (BundleSections.moduleSheaf E F V) (Module.finrank ℂ F) :=
  BundleSections.hasLocalFrames E F V

example (q : ℕ) : FiniteDimensional ℂ (moduleCohomology (BundleSections.moduleSheaf E F V) q) :=
  ANNSComparison.finiteDimensional_cohomology E X _ (BundleSections.hasLocalFrames E F V) q

example (q : ℕ) :
    bundleDolbeaultCohomology E X (BundleSections.moduleSheaf E F V)
      (BundleSections.hasLocalFrames E F V) 0 q ≃ₗ[ℂ]
      moduleCohomology (BundleSections.moduleSheaf E F V) q :=
  bundleDolbeaultZeroEquiv E X _ (BundleSections.hasLocalFrames E F V) q

example :
    bundleDolbeaultCohomology E X (BundleSections.moduleSheaf E F V)
      (BundleSections.hasLocalFrames E F V) 0 0 ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) F ∞ V :=
  (bundleDolbeaultZeroEquiv E X _ (BundleSections.hasLocalFrames E F V) 0).trans
    (BundleSections.cohomologyZero E F V)
end
```

The finiteness theorem and the Dolbeault comparisons use compactness and the Hausdorff assumption. The forms here have values in the bundle recovered from the local frames. In degree zero the composite lets you evaluate the resulting section of your original bundle. For $H^0$ alone, `BundleSections.finiteDimensional_cohomologyZero E F V` drops the finite-dimensionality assumption on the base model. For restriction and multiplication by a holomorphic function, use `BundleSections.onOpenEquiv_restrict` and `BundleSections.onOpenEquiv_smul`. For a bundle modeled on the complex line, [`LineCocycle.ofBundle`](#from-a-mathlib-line-bundle-to-its-cohomology) also gives access to the results stated for line bundles.

For example, the tangent bundle uses the manifold model `E` as its fiber model. For $q=0$ this comparison returns an actual holomorphic vector field, which you can evaluate at a point.

```lean
section
open Bundle
example (s : moduleCohomology (BundleSections.moduleSheaf E E (TangentSpace 𝓘(ℂ, E) : X → Type)) 0)
    (x : X) : TangentSpace 𝓘(ℂ, E) x :=
  (BundleSections.cohomologyZero E E (TangentSpace 𝓘(ℂ, E) : X → Type) s) x
end
```

## Check the rank of a locally free sheaf

Suppose you already have a sheaf of modules $N$. To use the bundle results below, you need local bases of the same finite size $r$ around every point. Mathlib's `N.IsLocallyFree` allows an infinite basis and different ranks on different components.

If you have Mathlib local generators that give bases indexed by types equivalent to `Fin r` on every open of the cover, use `HasLocallyFreeDataOfRank.hasLocalFrames`. If you have separate proofs of local freeness and finite type on a finite-dimensional complex manifold, check the dimension of each fiber $N_x/\mathfrak m_x N_x$. For a coherent sheaf, `hc.isFiniteType` supplies the second proof from `hc : IsCoherent N`. On a connected manifold you can check one fiber.

```lean
section
open HolomorphicModule
variable {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

example (q : N.LocalGeneratorsData.{0}) (hq : q.IsLocallyFreeData)
    (hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    HasLocalFrames N r :=
  HasLocallyFreeDataOfRank.hasLocalFrames ⟨q, hq, hr⟩

example (hl : N.IsLocallyFree) (ht : N.IsFiniteType)
    (hr : ∀ x : X, Module.finrank ℂ (moduleFiber N x) = r) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology N q) :=
  ANNSComparison.finiteDimensional_cohomology E X N
    (hasLocalFrames_of_isLocallyFree_of_isFiniteType_of_finrank hl ht hr) q

example (hf : HasLocalFrames N r) (x : X) :
    Module.finrank ℂ (moduleFiber N x) = r :=
  hf.finrank_moduleFiber x

example [PreconnectedSpace X] (x : X) (hl : N.IsLocallyFree) (ht : N.IsFiniteType) :
    HasLocalFrames N (Module.finrank ℂ (moduleFiber N x)) :=
  hasLocalFrames_of_isLocallyFree_of_isFiniteType_at hl ht x
end
```

In these examples only cohomology finiteness uses compactness and the Hausdorff assumption. On the empty manifold, the condition on all fibers is vacuous and every finite rank works.


## Take the class of a bundle-valued form

Let `hf` certify that the sheaf `N` has local frames of rank `r`. Write `bundleForms E X N hf p q` for the smooth $(p,q)$-forms with values in the associated bundle. The kernel of $\bar\partial$ in this space is `bundleDolbeaultCycles E X N hf p q`. The quotient by exact forms and the class map need no metric or compactness assumption.

On a compact Hausdorff complex manifold, the class of a closed $(0,q)$-form gives a class in $H^q(X,N)$.

```lean
example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r) (q : ℕ)
    (v : bundleDolbeaultCycles E X N hf 0 q) : moduleCohomology N q :=
  bundleDolbeaultZeroEquiv E X N hf q (bundleDolbeaultClass E X N hf 0 q v)
```

For general $p$, `bundleDolbeaultSheafEquiv` takes values in $H^q(X,\Omega_X^p\otimes N)$. To choose any closed representative of such a class, apply the inverse and use surjectivity of the class map.

```lean
example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r) (p q : ℕ)
    (u : moduleCohomology (HolomorphicForm.coefficientSheaf p N) q) :
    ∃ v : bundleDolbeaultCycles E X N hf p q,
      bundleDolbeaultClass E X N hf p q v = (bundleDolbeaultSheafEquiv E X N hf p q).symm u :=
  bundleDolbeaultClass_surjective E X N hf p q _
```

At $p=0$, `bundleDolbeaultSheafEquiv_zero` relates these two descriptions via $\Omega_X^0\otimes N\simeq N$.

## Forms with bundle coefficients

To recover the harmonic representative, choose Hermitian metrics `g` on the manifold and `h` on the bundle. On the compact Hausdorff manifold in the setup, `Classical.choice (BundleMetric.nonempty E X N hf)` supplies a bundle metric if none has been specified. No Kähler hypothesis is needed. For a class in the Dolbeault quotient, use `(g.bundleHarmonicDolbeaultEquiv hf h p q).symm`. For a sheaf cohomology class `u`, use the inverse of `g.bundleHarmonicEquiv hf h p q`. The next proof checks that the resulting form represents `u`.

```lean
example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r) (p q : ℕ)
    (g : HermitianMetric E X) (h : BundleMetric E X N hf)
    (u : moduleCohomology (HolomorphicForm.coefficientSheaf p N) q) :
    bundleDolbeaultSheafEquiv E X N hf p q
      (bundleDolbeaultClass E X N hf p q
        (g.bundleHarmonicCycle hf h p q ((g.bundleHarmonicEquiv hf h p q).symm u))) = u := by
  rw [← g.bundleHarmonicEquiv_apply, LinearEquiv.apply_symm_apply]
```

For the [orthogonal decomposition](MainTheorems.md#hermitian-metrics-and-the-decomposition-of-forms), give $X$ its Borel measurable space. Supply a Hermitian metric `g` on the manifold and a metric `h` on the bundle. The harmonic subspace depends on both metrics. The following proof selects the finiteness statement.

```lean
example [MeasurableSpace X] [BorelSpace X]
    {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
    (g : HermitianMetric E X) (h : BundleMetric E X N hf) (p q : ℕ) :
    FiniteDimensional ℂ (g.bundleHarmonicForms hf h p q) :=
  (g.bundle_decomposition hf h p q).finiteDimensional
```

Use `.isCompl` to split a form into a harmonic part and a sum of exact and coexact forms. The property `.disjointExactCoexact` makes the latter splitting unique. All [six properties](MainTheorems.md#hermitian-metrics-and-the-decomposition-of-forms) are available by name.

## Compute the Dolbeault index

For a locally free sheaf `N`, give a proof `hf` that it has local frames of rank `r`. The [Dolbeault index](MainTheorems.md#harmonic-representatives-and-the-dolbeault-index) is the index of $\bar\partial+\bar\partial^*$ from even to odd forms with values in the corresponding bundle. Rewrite it as the Euler characteristic to compute it from sheaf cohomology. To express it as a finite sum of Dolbeault dimensions, use vanishing above the dimension of the manifold and the comparison in holomorphic degree zero.

```lean
example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r) :
    dolbeaultOperatorIndex E X N hf = moduleEulerChar N :=
  dolbeaultOperatorIndex_eq_eulerChar E X N hf

example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r) :
    dolbeaultOperatorIndex E X N hf =
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℤ) ^ q * Module.finrank ℂ (bundleDolbeaultCohomology E X N hf 0 q) := by
  rw [dolbeaultOperatorIndex_eq_eulerChar,
    moduleEulerChar_eq_sum (n := Module.finrank ℂ E + 1)
      (fun _ hq ↦ ANNSComparison.subsingleton_cohomology E X N hf hq)]
  apply Finset.sum_congr rfl
  intro q _
  rw [(bundleDolbeaultZeroEquiv E X N hf q).finrank_eq]
```

For the trivial line on the Riemann sphere the index is one. Use the Euler characteristic of the structure sheaf and the fact that the sphere has genus zero.

```lean
open scoped RiemannSphere in
example : dolbeaultOperatorIndex ℂ RiemannSphere
    (LineCocycle.trivial ℂ RiemannSphere).moduleSheaf
    (LineCocycle.trivial ℂ RiemannSphere).hasLocalFrames = 1 := by
  rw [dolbeaultOperatorIndex_eq_eulerChar]
  change structureEulerChar ℂ RiemannSphere = 1
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  rw [structureEulerChar_curve, hg, Nat.cast_zero, sub_zero]
```

## From a Mathlib line bundle to its cohomology

For a holomorphic bundle `V` with model fiber `ℂ`, set `L := LineCocycle.ofBundle E V`. The last `X` in `LineCocycle E X X` indexes its cover. The isomorphism `LineCocycle.ofBundleModuleIso E V` sends a section over an open set to its scalar coefficients in the chosen local trivializations. For any $q$, `LineCocycle.ofBundleCohomologyEquiv E V q` transports a class from the section sheaf to `L.cohomology q`. In degree zero, evaluating the transported class gives the coefficient of the original section.

```lean
section
open Bundle
variable (V : X → Type) [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

example (q : ℕ) :
    moduleCohomology (BundleSections.moduleSheaf E ℂ V) q ≃ₗ[ℂ] (LineCocycle.ofBundle E V).cohomology q :=
  LineCocycle.ofBundleCohomologyEquiv E V q

example (c : moduleCohomology (BundleSections.moduleSheaf E ℂ V) 0) (x : X) :
    ((LineCocycle.ofBundle E V).cohomologyZero (LineCocycle.ofBundleCohomologyEquiv E V 0 c)).val x =
      LineCocycle.bundleCoord V x (BundleSections.cohomologyZero E ℂ V c x) := by
  rw [LineCocycle.ofBundleCohomologyEquiv_zero_apply]

example (s : ContMDiffSection 𝓘(ℂ, E) ℂ ∞ V) (x : X) :
    (LineCocycle.ofBundleSectionsEquiv E V s).val x = LineCocycle.bundleCoord V x (s x) :=
  LineCocycle.ofBundleSectionsEquiv_apply E V s x

example (s : ContMDiffSection 𝓘(ℂ, E) ℂ ∞ V) (x : X) :
    LineCocycle.ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x (s x)) =
      TotalSpace.mk' ℂ x
        (((LineCocycle.ofBundle E V).sectionsEquiv (LineCocycle.ofBundleSectionsEquiv E V s)) x) :=
  LineCocycle.ofBundleTotalDiffeomorph_section E V s x

example (q : ℕ) : FiniteDimensional ℂ ((LineCocycle.ofBundle E V).cohomology q) :=
  (LineCocycle.ofBundle E V).finiteDimensional_cohomology q

example {ι : Type*} (L : LineCocycle E X ι) (q : ℕ) :
    moduleCohomology (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) q ≃ₗ[ℂ]
      L.cohomology q :=
  L.cocycleCohomologyEquiv q
```

The same coefficients give a biholomorphic map of total spaces over the identity of `X`. The fourth example shows that it carries the graph of a section to the graph of the corresponding section of the glued bundle.

If you start with a cocycle `L`, the last example compares the cohomology of its glued bundle with that of `L`. Use `L.sectionsEquiv` to turn a global section of `L` into a Mathlib section of this bundle. To go back from any of the linear equivalences above, use `.symm`. The comparisons require neither compactness nor the Hausdorff assumption. The finiteness theorem uses both.

## Tensor products, duals and pullbacks of line bundles

Keep the same bundle `V`. Suppose a local section $s$ has coefficient $a$ in the preferred frame at $x$. The section $s\otimes s$ then has coefficient $a^2$ in the tensor square of that frame. The first example computes this coefficient using the [isomorphism of sheaves](ComplexGeometry/LineBundle/Section/BundleOperations.lean).

If the coefficient of $s$ is $1$, you can read off the coefficient of a dual section $u$ by evaluating $u$ on $s$. For a holomorphic map $f$, you can convert a section into cocycle form before or after [pullback](ComplexGeometry/LineBundle/Section/BundlePullback.lean). The last example uses a self-map to keep the notation short. The two manifolds may have different dimensions.

```lean
open HolomorphicModule Opposite TopologicalSpace

example (U : Opens X) (s : onOpen (BundleSections.moduleSheaf E ℂ V) U)
    (x : U) (a : ℂ) (ha : LineCocycle.bundleCoord V x.val
      ((BundleSections.onOpenEquiv E ℂ V U s).val x) = a) :
    (((LineCocycle.bundleTensorModuleIso E V V).hom.val.app (op U) (sectionTensor s s)) :
      ((LineCocycle.ofBundle E V).tensor (LineCocycle.ofBundle E V)).sectionsOn U).val x = a ^ 2 := by
  rw [LineCocycle.bundleTensorModuleIso_apply, ha, pow_two]

example (U : Opens X) (s : onOpen (BundleSections.moduleSheaf E ℂ V) U)
    (u : onOpen (moduleDual (BundleSections.moduleSheaf E ℂ V)) U) (x : U)
    (hs : LineCocycle.bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V U s).val x) = 1) :
    (((LineCocycle.bundleDualModuleIso E V).hom.val.app (op U) u) :
      ((LineCocycle.ofBundle E V).homLine (LineCocycle.trivial E X)).sectionsOn U).val x =
        dualAt u le_rfl s x := by
  have h := LineCocycle.bundleDualModuleIso_apply E V U U le_rfl s u x
  rw [hs, mul_one] at h
  exact h

open scoped Bundle

example (f : ContMDiffMap 𝓘(ℂ,E) 𝓘(ℂ,E) X X ∞)
    (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) :
    (LineCocycle.ofBundlePullbackIso E V f).sectionsEquiv
        (LineCocycle.ofBundleSectionsEquiv E (f *ᵖ V) (LineCocycle.pullbackBundleSections E V f s)) =
      (LineCocycle.ofBundle E V).pullbackSections f.contMDiff
        (LineCocycle.ofBundleSectionsEquiv E V s) :=
  LineCocycle.ofBundlePullbackIso_sections E V f s
end
```

## Vanishing for a positive line bundle

Let `L` be a line cocycle, for example `LineCocycle.ofBundle E V`. A metric on it is a term `a` of `SurfaceAnalysis.Curvature.Weight L`, which gives the norm $e^{u_i}\lvert c\rvert$ of a vector with coefficient $c$ in the frame of $i$. If its curvature form is positive, the groups $H^q(X,K_X\otimes L)$ vanish for $q\gt0$, and more generally $H^q(X,\Omega_X^p\otimes L)$ vanishes for $p+q\gt n$. No Kähler metric is needed as input.

```lean
example {ι : Type*} {L : LineCocycle E X ι} (a : SurfaceAnalysis.Curvature.Weight L)
    (ha : a.IsPositive) (q : ℕ) (hq : 0 < q) :
    Subsingleton (((canonicalLine E X).tensor L).cohomology q) :=
  kodaira_vanishing a ha hq

example {ι : Type*} {L : LineCocycle E X ι} (a : SurfaceAnalysis.Curvature.Weight L)
    (ha : a.IsPositive) (p q : ℕ) (hpq : Module.finrank ℂ E < p + q) :
    Subsingleton (moduleCohomology (HolomorphicForm.coefficientSheaf p L.moduleSheaf) q) :=
  nakano_vanishing a ha hpq
```

Every line cocycle on a compact Hausdorff manifold has a metric, by `SurfaceAnalysis.Curvature.weight_exists`. Positivity must be proved for the metric at hand. The condition `a.IsPositive` says that $\theta(v,iv)\gt0$ for the curvature form $\theta=$ `a.form` and all nonzero tangent vectors $v$.

On the Riemann sphere the line bundle `hyperplane` of degree one has the metric `hyperplaneWeight` with weight $-\tfrac12\log(1+\lvert z\rvert^2)$. Its curvature form is positive and is the fundamental form of the Kähler metric `fubiniStudyMetric`. The group in the first example can also be computed from Riemann–Roch, since $K\otimes\mathcal O(1)$ has degree $-1$.

```lean
section SpherePositivity
open RiemannSphere
open scoped RiemannSphere

example : Subsingleton (((canonicalLine ℂ RiemannSphere).tensor hyperplane).cohomology 1) :=
  kodaira_vanishing hyperplaneWeight isPositive_hyperplaneWeight one_pos

example : fubiniStudyMetric.fundamentalForm = hyperplaneWeight.form ∧ fubiniStudyMetric.IsKahler :=
  ⟨fundamentalForm_fubiniStudyMetric, isKahler_fubiniStudyMetric⟩
end SpherePositivity
```

The [vanishing theorems](MainTheorems.md#kodaira-and-nakano-vanishing) also describe the operator that appears in the proof.

## Recognize an elliptic fibration

Let `p` be a holomorphic map from a compact Hausdorff complex surface to a Hausdorff complex curve. Suppose both spaces are connected. To prove that `p` is an elliptic fibration, it suffices to find **one connected regular fiber of genus one**. In this example `d` is the dimension of the surface, `hy` says that the differential is surjective along the fiber, and `hg` uses the complex structure on that fiber.

```lean
example [ConnectedSpace X] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : X → B}
    (d : Module.finrank ℂ E = 2) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularCurveFiberAtlas d hp b hy).genus = 1) :
    IsEllipticFibration E p :=
  IsEllipticFibration.of_regularFiber hp hp.continuous.isProperMap d b hy hc hg

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    {p : X → B} (f : IsEllipticFibration E p) (c : B)
    (hz : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularCurveFiberAtlas f.dimension f.holomorphic c hz).genus = 1 :=
  f.regularFiber_genus_eq_one c hz
```

Compactness supplies properness here. For a noncompact surface, pass a proof of `IsProperMap p` in the same position. A regular value outside the image has empty fiber, so it cannot satisfy `hc`.

The second example reads off the genus at any regular value `c`. Both examples work if you omit `[FiniteDimensional ℂ E]` from the setup. To recover the linear splitting used in earlier proofs, use `f.regular_genus`. If you omitted the instance, first write `letI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ f.dimension` in the proof.

The [classification of singular fibers](MainTheorems.md#kodaira-fiber-types) also requires relative minimality.

## Recognize a multiple fiber

Suppose `f` is a relatively minimal elliptic fibration and the fiber over `b` has multiplicity greater than one. Its multiplicity is the greatest common divisor of its component weights. You can read it as `f.fiberMultiplicity b` without enumerating the components. The Kodaira type must be $I_n$ for some $n\geq 0$. This includes $I_0$ for smooth elliptic support.

```lean
example [PreconnectedSpace X] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {p : X → B}
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
    (b : B) (hmult : 1 < f.fiberMultiplicity b) :
    ∃! t : KodairaFiberType, f.FiberGeometry b t ∧ ∃ n, t = .I n := by
  obtain ⟨t, ht⟩ := f.fiberGeometry_exists b hm
  exact ⟨t, ⟨ht, f.fiberGeometry_multiple b hm hmult ht⟩,
    fun _ hu ↦ f.fiberGeometry_unique b hu.1 ht⟩
```

Use `f.kodaira_fiber_classification b hm` for the [full statement](MainTheorems.md#kodaira-fiber-types), including the component weights and the geometry of reducible fibers.

## Recognize a rational ruled surface

If `h` presents a ruled surface over a curve of genus `g`, use the genus directly. Here is the genus-zero direction of the [rationality criterion](MainTheorems.md#ten-classes-of-compact-complex-surfaces).

```lean
example {g : ℕ} (h : IsRuledSurface E X g) (hg : g = 0) : IsRationalSurface E X :=
  h.isRationalSurface_iff_genus_zero.mpr hg
```

## Test the twelfth plurigenus

For a relatively minimal elliptic fibration over a curve of genus zero, vanishing of the twelfth plurigenus is equivalent to Kodaira dimension $-\infty$. Here `⊥` denotes $-\infty$.

```lean
example [PreconnectedSpace X] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
    (hb : curveGenus B = 0) (h : plurigenus E X 12 = 0) :
    kodairaDimension E X = ⊥ :=
  (f.kodairaDimension_eq_bot_iff_plurigenus_twelve hm hb).mpr h
```

## Identify a Kodaira surface

For a minimal model `M` of a compact connected complex surface `X`, use the invariants of `X` to distinguish the two [Kodaira types](MainTheorems.md#ten-classes-of-compact-complex-surfaces). Both have Kodaira dimension zero. Their first Betti numbers differ.

```lean
example [ConnectedSpace X] (M : MinimalModel E X) (h : kodairaDimension E X = 0)
    (hb : firstBettiNumber X = 3) : IsPrimaryKodairaSurface E M.Space :=
  M.isPrimaryKodairaSurface_iff.mpr ⟨h, hb⟩

example [ConnectedSpace X] (M : MinimalModel E X) (h : kodairaDimension E X = 0)
    (hb : firstBettiNumber X = 1) : IsSecondaryKodairaSurface E M.Space :=
  M.isSecondaryKodairaSurface_iff.mpr ⟨h, hb⟩
```

## Count point contractions

For a minimal model `M` of a compact connected Hausdorff complex surface `X`, each point contraction lowers the topological Euler characteristic by one. The [difference of the Euler numbers](MainTheorems.md#euler-numbers-of-compact-complex-surfaces) counts the contractions. Both numbers use the same definition in terms of Betti numbers. If you have [Noether's identity](hrr/README.md#noethers-formula-on-a-surface) for the original surface, the second example transfers it to the minimal model. The proof `M.minimal.dimension` supplies the common complex dimension of the two surfaces.

```lean
example [ConnectedSpace X] (M : MinimalModel E X) :
    topologicalEulerChar X - topologicalEulerChar M.Space = (M.steps : ℤ) := by
  rw [M.eulerChar_eq]
  omega

example [ConnectedSpace X] (M : MinimalModel E X)
    (h : canonicalSquare X M.minimal.dimension + topologicalEulerChar X = 12 * structureEulerChar E X) :
    canonicalSquare M.Space M.minimal.dimension + topologicalEulerChar M.Space =
      12 * structureEulerChar E M.Space :=
  M.noether_eq_iff.mp h
```

## Descend a section to a curve

Let `p : X → B` be a proper, open, surjective holomorphic map to a complex curve. Suppose its regular fibers are connected. For a line bundle `L` on the curve and an open set `U`, any holomorphic section of the pulled-back bundle on $p^{-1}(U)$ comes from a unique section on `U`. This works even when `U` contains critical values.

```lean
example {B ι : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (ho : IsOpenMap p) (hs : Function.Surjective p) (hpr : IsProperMap p)
    (hc : ∀ b, (∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
    (L : LineCocycle ℂ B ι) (U : TopologicalSpace.Opens B)
    (t : (L.pullback hp).sectionsOn (fiberTube hp.continuous U)) :
    ∃! s : L.sectionsOn U, L.pullbackOn hp U s = t :=
  (L.bijective_pullbackOn_curve hp ho hs hpr hc U).existsUnique t
```

Here `fiberTube hp.continuous U` is the full inverse image of `U`. This example also works if you omit `[CompactSpace X]` and `[T2Space X]` from the setup. Use `(L.curvePullbackEquivOn hp ho hs hpr hc U).symm t` to get the descended section itself. The linear equivalences on opens assemble into the sheaf isomorphism `L.curvePullbackDirectImageIso hp ho hs hpr hc`. Its action on sections is given by `L.curvePullbackDirectImageIso_hom_app`.

## Vanishing on a regular fiber

Let `p` be a proper holomorphic map to a curve and let `L` be a line bundle on the total space. Assume both spaces are Hausdorff and the base is preconnected. The total space may be disconnected. If there are no nonzero sections on one regular fiber, the same holds on every regular fiber outside a closed discrete subset of the base.

```lean
open Filter in
example {B ι : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [PreconnectedSpace B]
    {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (L : LineCocycle E X ι) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (h : ∀ s : regularFiberSections hp L b hd, s = 0) :
    ∀ᶠ c in Filter.codiscrete B, ∀ hc, ∀ s : regularFiberSections hp L c hc, s = 0 := by
  obtain ⟨r, lower, generic⟩ := exists_generic_regularFiberSectionDimension hp L hpr
  filter_upwards [generic] with c hdim
  intro hc s
  by_contra hs
  have hpos := (regularFiberSectionDimension_pos_iff hp L c hc
    (hpr.isCompact_preimage isCompact_singleton)).mpr ⟨s, hs⟩
  have hr : 1 ≤ r := hpos.trans_eq (hdim hc)
  obtain ⟨t, ht⟩ := (regularFiberSectionDimension_pos_iff hp L b hd
    (hpr.isCompact_preimage isCompact_singleton)).mp (hr.trans (lower b hd))
  exact ht (h t)
```

Use `regularFiberSections hp L b hd` for the section space. The theorem `regularFiberSections_eq` identifies it with the sections computed using any embedded atlas on that fiber. For noncompact fibers, remember that `Module.finrank` returns zero if the space is infinite-dimensional. Here properness makes each fiber compact. On a compact Hausdorff fiber, [`regularFiberSections_finiteDimensional`](ComplexGeometry/Fibration/DirectImage/Frame/RegularFiberDimension.lean) gives finite dimensionality. Use `regularFiberSectionDimension_pos_iff` to pass between positive dimension and existence of a nonzero section.

The hypothesis `hd` says that the differential is surjective at every point over `b`. An empty fiber satisfies it and has section dimension zero. The generic dimension `r` is a lower bound on every regular fiber. A nonzero section at a value `c` where the dimension equals `r` would force a nonzero section at `b`. Use `closed_discrete_regularFiberSections_of_eq_zero` to work with the exceptional set itself. This result concerns regular fibers and makes no assertion about the dimension on a singular fiber.

## Describe an effective divisor

An effective Cartier divisor can be given by a line bundle `L` and a section `s` whose nonzero locus is dense. On a disconnected manifold, the condition `s ≠ 0` alone allows the section to vanish identically on a component. Keep the multiplicities by using the local equations of `s`.

To go in the other direction, start with `D : CartierEquations E X ι`. Its line bundle is `D.line`. The coefficients of its canonical section recover the equations on each member of the cover.

```lean
section
variable {ι : Type*} (D : CartierEquations E X ι)

example (i : ι) (x : X) (hx : x ∈ D.domain i) :
    D.line.coeff D.canonicalSection.val i x = D.equation i x :=
  D.coeff_canonicalSection hx

example : Dense {x | D.canonicalSection.val x ≠ 0} :=
  D.dense_ne_zero

example (i : ι) (x : X) (hx : x ∈ D.domain i) :
    (CartierEquations.ofSection D.line D.canonicalSection D.dense_ne_zero).equation i x =
      D.equation i x :=
  D.ofSection_canonicalSection_equation hx

variable (L : LineCocycle E X ι) (s : L.sections) (hs : Dense {x | s.val x ≠ 0})

example (i : ι) (x : X) :
    (CartierEquations.ofSection L s hs).equation i x = L.coeff s.val i x :=
  CartierEquations.ofSection_equation L s hs i x

example : ∃! e : L.Iso (CartierEquations.ofSection L s hs).line,
    e.sectionsEquiv s = (CartierEquations.ofSection L s hs).canonicalSection :=
  CartierEquations.existsUnique_ofSection_iso L s hs
end
```

To construct `D`, supply an open cover, a holomorphic function on each member and proofs of two further conditions. The field `nonzero` says that every point of the domain is a limit of points where the equation does not vanish. The field `agree` compares the equations on overlaps. With a single equation, `LocallyAssociatedAt.refl` proves it. Here is the double line $z^2=0$ in $\mathbb C^2$.

```lean
namespace DoubleLineExample

def doubleLine : CartierEquations (ℂ × ℂ) (ℂ × ℂ) Unit where
  domain _ := ⊤
  indexAt _ := ()
  mem_domain _ := trivial
  equation _ p := p.1 ^ 2
  regular _ _ _ := (contDiff_fst.pow 2).contMDiff.contMDiffAt
  nonzero _ x _ := by
    have hd : Dense {p : ℂ × ℂ | p.1 ≠ 0} :=
      (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_fst
    exact (mem_closure_iff_frequently.mp (hd x)).mono fun _ h ↦ pow_ne_zero 2 h
  agree _ _ x _ _ := LocallyAssociatedAt.refl _ x

example (p : ℂ × ℂ) :
    doubleLine.line.coeff doubleLine.canonicalSection.val () p = p.1 ^ 2 :=
  doubleLine.coeff_canonicalSection trivial

end DoubleLineExample
```

The constructions above work on a charted space, even with an infinite-dimensional model. They need neither compactness nor the Hausdorff condition.

Use `LineCocycle.existsUnique_iso_iff_locallyAssociated` to compare two pairs. They give the same divisor exactly when their local equations differ by holomorphic units. The isomorphism of line bundles carrying one section to the other is then unique. At a common zero you can use `D.factor_eq` to compute the transition from the relation on a neighborhood. For example, the multiplier taking $z^2$ to $2z^2$ at zero is $2$.

On a compact Hausdorff complex surface, arithmetic adjunction applies to the whole divisor, including multiplicities. Tensoring two sections adds their divisors. By `LineCocycle.tensorSections_apply` the values are multiplied, and by `LineCocycle.tensor_coeff_mul` so are the local coefficients. The formula also applies to two copies of the same divisor.

```lean
section
open LineCocycle
variable {ι : Type*} (D : CartierEquations E X ι) (d : Module.finrank ℂ E = 2)

example {κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)
    (s : L.sections) (t : K.sections) (x : X) :
    (L.tensorSections K s t).val x = s.val x * t.val x :=
  L.tensorSections_apply K s t x

example (i : ι) (x : X) (hx : x ∈ D.domain i) :
    (D.line.tensor D.line).coeff
      (D.line.tensorSections D.line D.canonicalSection D.canonicalSection).val (i, i) x =
        D.equation i x * D.equation i x := by
  change (D.line.tensor D.line).coeff (D.canonicalSection.val * D.canonicalSection.val) (i, i) x = _
  rw [tensor_coeff_mul, D.coeff_canonicalSection hx]

example : 2 * arithmeticGenus D.canonicalSection - 2 =
    (canonicalLine E X).intersectionNumber d D.line + D.line.intersectionNumber d D.line :=
  arithmeticGenus_adjunction d D.dense_ne_zero

example : arithmeticGenus (D.line.tensorSections D.line D.canonicalSection D.canonicalSection) =
    arithmeticGenus D.canonicalSection + arithmeticGenus D.canonicalSection +
      D.line.intersectionNumber d D.line - 1 :=
  arithmeticGenus_add d D.dense_ne_zero D.dense_ne_zero
end
```

## From a divisor on a curve to its line bundle

On a complex curve, use `D : Function.locallyFinsupp C ℤ`. Its value at a point is the signed multiplicity, and `CurveDivisor.line D` is $\mathcal O_C(D)$. For $D\ge 0$ the canonical section has vanishing order $D(x)$ at $x$. Use `point_nonneg p` twice to construct the canonical section for a double point. Its order at `p` is two. The examples also recover the original divisor and compute its degree in the compact connected case. On a compact curve, `CurveDivisor.toWeil` also identifies the divisor with a finite sum. Use `toWeil_le_iff` to compare multiplicities point by point.

```lean
section
open CurveDivisor
open TauCeti.AlgebraicGeometry (WeilDivisor)
example {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] (D : Function.locallyFinsupp C ℤ) (h : 0 ≤ D) (x : C) :
    (line D).vanishingOrder (canonicalSection D h) x = ((D x).toNat : ENat) :=
  vanishingOrder_canonicalSection D h x

example {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] (p : C) :
    (line (point p + point p)).vanishingOrder
      (canonicalSection (point p + point p) (add_nonneg (point_nonneg p) (point_nonneg p))) p = 2 := by
  rw [vanishingOrder_canonicalSection]
  simp [point]

example {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] (D : Function.locallyFinsupp C ℤ) (h : 0 ≤ D) :
    (line D).zeroDivisorOfDense (canonicalSection D h)
      (canonicalSection_dense_ne_zero D h) = D :=
  zeroDivisorOfDense_canonicalSection D h

example {C ι : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] (L : LineCocycle ℂ C ι)
    (s : L.sections) (hs : Dense {x | s.val x ≠ 0}) :
    ∃! e : (line (L.zeroDivisorOfDense s hs)).Iso L,
      e.sectionsEquiv (canonicalSection _ (L.zeroDivisorOfDense_nonneg hs)) = s :=
  LineCocycle.existsUnique_iso_zeroDivisorOfDense hs

example {C : Type*} [TopologicalSpace C] [CompactSpace C]
    (A : WeilDivisor C) : toWeil (toWeil.symm A) = A :=
  toWeil.apply_symm_apply A

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C]

example (D : Function.locallyFinsupp C ℤ) (U : TopologicalSpace.Opens C)
    (s : (line D).sectionsOn U) (x : U) (hx : D x.val = 0) :
    (divisorSectionsEquiv D U s).val x = s.val x :=
  divisorSectionsEquiv_apply D U s x hx

example (D : Function.locallyFinsupp C ℤ) (U : TopologicalSpace.Opens C)
    (s : (line D).sectionsOn U) (x : U) (hx : 0 < D x.val) :
    (divisorSectionsEquiv D U s).val x = 0 :=
  TauCeti.RiemannSurface.apply_eq_zero_of_mem_divisorSections
    (divisorSectionsEquiv D U s).property (x := x) (by rwa [toWeil_apply])

example [ConnectedSpace C] (A : WeilDivisor C) :
    (line (toWeil.symm A)).degree = WeilDivisor.degree A := by
  rw [LineCocycle.degree_divisor, ← degree_toWeil, toWeil.apply_symm_apply]

example [ConnectedSpace C] (p : C) : (line (point p + point p)).degree = 2 := by
  rw [LineCocycle.degree_divisor, map_add, degree_point]
  decide
end
```

For the reverse construction on a possibly disconnected curve, assume that the nonzero locus of `s : L.sections` is dense. Use `L.zeroDivisorOfDense s hs`. Read off each multiplicity with `LineCocycle.zeroDivisorOfDense_apply`. The example uses `LineCocycle.existsUnique_iso_zeroDivisorOfDense` to send the canonical section to `s`. More generally, `LineCocycle.zeroDivisorOfDense_eq_iff_existsUnique_iso` characterizes when two sections have the same zero divisor. In the forward direction, `CurveDivisor.canonicalSection_dense_ne_zero` gives the density hypothesis and `CurveDivisor.zeroDivisorOfDense_canonicalSection` recovers the original divisor. Use `CurveDivisor.tensorIso_canonicalSections` to multiply canonical sections when adding two effective divisors.

For the description by meromorphic functions, use `CurveDivisor.divisorSectionsEquiv D U` on an open set $U$. Its value agrees with the preferred coefficient of the original section at points where $D(x)=0$. The local meromorphic order must be at least $-D(x)$. At a point with $D(x)>0$, a pole is allowed and the meromorphic representative stores the value zero, even for a regular germ. This normalization says nothing about the value of the original section there. The comparison between the degree of the line bundle and the sum of the multiplicities assumes that the curve is connected.

## The Riemann sphere and its square

Choose a point $p$ on the Riemann sphere. The divisor $2p$ has degree two and the sphere has genus zero, so Riemann–Roch gives $h^0-h^1=2+1-0=3$ for $\mathcal O(2p)$. Here $h^q$ denotes the complex dimension of the $q$th sheaf cohomology group.

```lean
section SphereRiemannRoch
open CurveDivisor Module
open scoped RiemannSphere

example (p : RiemannSphere) :
    (finrank ℂ (line (point p + point p)).sections : ℤ) -
      finrank ℂ ((line (point p + point p)).cohomology 1) = 3 := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  rw [LineCocycle.riemannRoch, LineCocycle.degree_divisor, map_add, degree_point, hg]
  norm_num
end SphereRiemannRoch
```

Now take the product of two Riemann spheres. The projection to the second factor is a holomorphic sphere bundle over a curve of genus zero, so the surface is rational. Its Kodaira dimension is $-\infty$ and its first Betti number is zero. Apply the [classification](MainTheorems.md#ten-classes-of-compact-complex-surfaces) to obtain a minimal model, then use these two invariants of the original surface to identify the class of every minimal model.

`productCharts F D Y B` is Mathlib’s `prodChartedSpace F Y D B`. Here the model is `ℂ × ℂ`. Register the product charts and the manifold instance locally so the declarations apply just to this section.

```lean
section ProductOfSpheres
open Module
open scoped RiemannSphere

attribute [local instance] productCharts isManifold_product

example : Nonempty (MinimalModel (ℂ × ℂ) (RiemannSphere × RiemannSphere)) := by
  have hd : finrank ℂ (ℂ × ℂ) = 2 := by simp [finrank_prod]
  obtain ⟨M, _⟩ := (enriques_kodaira_classification
    (X := RiemannSphere × RiemannSphere) hd).1
  exact ⟨M⟩

theorem hasClass_rational_of_spheres (M : MinimalModel (ℂ × ℂ) (RiemannSphere × RiemannSphere)) :
    M.HasClass .rational := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  have hp := isHolomorphicFiberBundle_product_snd ℂ ℂ RiemannSphere RiemannSphere
  have h := hp.isRationalSurface_of_genus_zero hg
  exact (M.hasClass_iff_matches .rational).mpr
    ⟨h.kodairaDimension_eq_bot, h.firstBettiNumber_eq_zero⟩

example (M : MinimalModel (ℂ × ℂ) (RiemannSphere × RiemannSphere)) : ¬ M.HasClass .k3 := by
  intro h
  cases M.existsUnique_hasClass.unique (hasClass_rational_of_spheres M) h
end ProductOfSpheres
```

Here `MinimalModel.exists_hasClass` gives a class for every minimal model, and `MinimalModel.existsUnique_hasClass` says that it is unique. The last example uses uniqueness to exclude the K3 class. For two minimal models of the same surface, `MinimalModel.hasClass_iff` says that they have the same class.

## From a smooth hypersurface to its divisor line

Given `h : IsSmoothHypersurface F E S` for a closed smooth hypersurface `S`, the [divisor line](ComplexGeometry/Divisor/Hypersurface/Cartier.lean) is `h.line` and its canonical section is `h.canonicalSection`. The local equations for `S` can differ by a nowhere-zero holomorphic factor on an overlap. They give the local expressions of this one section.

If you already have a section `s` of a line bundle `L`, show that its zero set is exactly `S` and its differential is surjective there. These are the two fields of [`LineCocycle.IsDefiningSection`](ComplexGeometry/Divisor/DefiningSection/Basic.lean). Use `h.picardClass_eq hs` to compare classes in the Picard group. To work with the isomorphism itself, use `h.existsUnique_iso hs`. The condition on the sections singles out a unique isomorphism.

```lean
section DivisorLine

variable {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S : Set X} (h : IsSmoothHypersurface F E S)
    {L : LineCocycle E X ι} {s : L.sections}

example (hs : LineCocycle.IsDefiningSection s S) :
    h.line.picardClass = L.picardClass :=
  h.picardClass_eq hs

example (hs : LineCocycle.IsDefiningSection s S) :
    ∃! d : h.line.Iso L, d.sectionsEquiv h.canonicalSection = s :=
  h.existsUnique_iso hs

end DivisorLine
```

Both results hold without compactness or the Hausdorff assumption. A section with a multiple zero need not be a defining section for its support. For example, $z^2$ vanishes on the same subset of $\mathbb C$ as $z$, but its derivative at zero vanishes. For divisors with multiplicities, keep the [local equations](ComplexGeometry/Divisor/Equation/CartierEquations.lean) or the section, including its order of vanishing.

## Compute a self-intersection by adjunction

For a compact connected Hausdorff curve on a complex surface, [adjunction](ComplexGeometry/Surface/Adjunction/AdjunctionGenus.lean) gives $K_X\cdot B+B^2=\deg K_B$. In genus zero, if the canonical line of the surface has degree zero on the curve, then $B^2=-2$. A trivial canonical line gives one instance of this hypothesis.

```lean
section
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ i)
  (C : IsSmoothHypersurface ℂ E (Set.range i))

example (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, E) i b)) :
    (canonicalLine E X).degreeOnCurve hi + C.selfIntersection hi = (canonicalLine ℂ B).degree :=
  C.adjunction_degree hi hd

example (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, E) i b))
    (hg : curveGenus B = 0) (hk : (canonicalLine E X).degreeOnCurve hi = 0) :
    C.selfIntersection hi = -2 := by
  simpa [hg, hk] using C.adjunction_genus hi hd
end
```

Here `hd` makes the holomorphic map an immersion. Both examples bind `hd` explicitly because it occurs only in the proof. If you declare it as a section variable, put `include hd in` before the example. The formula uses the degree of the divisor line pulled back to `B`. For an embedding, this degree is the self-intersection of the image. The ambient surface can be noncompact.

See the [theorem guide](MainTheorems.md) for the hypotheses and the [conventions](Conventions.md) for the normalization of Chern classes and integration.

## Compute the order of contact

In $\mathbb C^2$ the graph $w=z^n$ meets the axis $w=0$ at the origin with order $n$ for $n>0$. For $n=0$ the graph misses the axis and the order is zero. The local equation $f(z,w)=w$ has surjective differential. This lets us use `intersectionOrder_eq` to compute the [local intersection order](ComplexGeometry/Surface/Intersection/Local/LocalIntersection.lean) from the single function $f(z,z^n)=z^n$.

```lean
namespace ContactExample

def axis : Set (ℂ × ℂ) := {p | p.2 = 0}

theorem equation (x : ℂ × ℂ) :
    IsRegularEquationAt (ℂ × ℂ) axis Prod.snd x := by
  let p := ContinuousLinearMap.snd ℂ ℂ ℂ
  refine ⟨p.contDiff.contMDiff.contMDiffAt, Filter.Eventually.of_forall (fun _ ↦ Iff.rfl), ?_⟩
  intro _
  change Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) p x)
  rw [mfderiv_eq_fderiv, p.fderiv]
  exact fun z ↦ ⟨(0, z), rfl⟩

theorem smooth : IsSmoothHypersurface ℂ (ℂ × ℂ) axis :=
  (isSmoothHypersurface_iff_local_equations_of_finrank
    (F := ℂ) (E := ℂ × ℂ) (S := axis) (by simp [Module.finrank_prod])).mpr
    fun x ↦ ⟨_, equation x⟩

example (n : ℕ) :
    smooth.intersectionOrder
      (i := fun z : ℂ ↦ (z, z ^ n))
      (contDiff_id.prodMk (contDiff_id.pow n)).contMDiff 0 = n := by
  rw [smooth.intersectionOrder_eq _ (equation _)]
  change curveOrderAt (fun z : ℂ ↦ id z ^ n) 0 = _
  rw [curveOrderAt_pow contMDiffAt_id, curveOrderAt_model, analyticOrderAt_id]
  simp

end ContactExample
```

## Blow up a point

Given `a : X` and a proof `d` that the complex dimension of `X` is two, use [`BlowupAt d a`](ComplexGeometry/Surface/Blowup/AtPoint.lean) for the new surface. Its projection `BlowupAt.blowdown d a` is a [point blowdown](ComplexGeometry/Surface/MinimalModel/Sequence/PointBlowdown.lean). The fiber over `a` is the image of `BlowupAt.exceptional d a`. Its self-intersection is $-1$. On a compact Hausdorff surface, the second Betti number increases by one and the canonical square decreases by one. The plurigenera and the Kodaira dimension do not change.

```lean
example (d : Module.finrank ℂ E = 2) (a : X) :
    IsPointBlowdown E (BlowupAt.blowdown d a) :=
  BlowupAt.isPointBlowdown d a

example (d : Module.finrank ℂ E = 2) (a : X) :
    Set.range (BlowupAt.exceptional d a) = (BlowupAt.blowdown d a) ⁻¹' {a} :=
  BlowupAt.range_exceptional d a

example (d : Module.finrank ℂ E = 2) (a : X) :
    (BlowupAt.isEmbeddedRationalCurve d a).selfIntersection d = -1 :=
  BlowupAt.selfIntersection d a

example (d : Module.finrank ℂ E = 2) (a : X) :
    firstBettiNumber (BlowupAt d a) = firstBettiNumber X :=
  (BlowupAt.isPointBlowdown d a).bettiNumbers.1

example (d : Module.finrank ℂ E = 2) (a : X) :
    bettiNumber (BlowupAt d a) 2 = bettiNumber X 2 + 1 :=
  (BlowupAt.isPointBlowdown d a).bettiNumbers.2

example (d : Module.finrank ℂ E = 2) (a : X) :
    canonicalSquare (BlowupAt d a) d = canonicalSquare X d - 1 :=
  (BlowupAt.isPointBlowdown d a).canonicalSquare_eq d

example (d : Module.finrank ℂ E = 2) (a : X) (n : ℕ) :
    plurigenus E (BlowupAt d a) n = plurigenus E X n :=
  (BlowupAt.isPointBlowdown d a).plurigenus_eq n

example (d : Module.finrank ℂ E = 2) (a : X) :
    kodairaDimension E (BlowupAt d a) = kodairaDimension E X :=
  (BlowupAt.isPointBlowdown d a).kodairaDimension_eq
```

Among these examples, the Betti number and canonical square formulas assume compactness. If you start from a map `p : Y → X` known to be a point blowdown, you can recover the center and identify `Y` with the blow-up of `X` at that point. If you already work with a coordinate system `e`, use [the comparison over the base](MainTheorems.md#blowing-up-a-point) to move a point to the coordinate model while preserving its projection.

```lean
example {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]
    {p : Y → X} (hp : IsPointBlowdown E p) :
    ∃ (a : X) (φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ BlowupAt hp.finrank_eq_two a),
      ∀ y, BlowupAt.blowdown hp.finrank_eq_two a (φ y) = p y :=
  (isPointBlowdown_iff_exists_blowupAt p hp.finrank_eq_two).mp hp

example (d : Module.finrank ℂ E = 2) (a : X)
    (e : E ≃L[ℂ] ℂ × ℂ) (x : BlowupAt d a) :
    PointBlowup.blowdown e a (BlowupAt.coordinateEquiv d a e x) =
      BlowupAt.blowdown d a x :=
  BlowupAt.coordinateEquiv_blowdown d a e x
```

## The canonical line and top forms

For integer powers of the canonical line $K_X$, start with `(canonicalLine E X).power m`. On an open set, `canonicalLineEquivOn` identifies its sections with `canonicalPower` by keeping the same coefficients. Restricting the canonical line to an open submanifold also preserves these values. A local biholomorphism acts on $K_X^m$ by pullback with the $m$th power of the Jacobian determinant. This works for negative $m$ because the determinant never vanishes.

Holomorphic top forms and sections of $K_X$ form isomorphic sheaves. For an ordered basis `b` of the model space, `HolomorphicForm.topIso X b` evaluates a form on `b`.

```lean
section
open TopologicalSpace HolomorphicForm

example {n : ℕ} (b : Module.Basis (Fin n) ℂ E) :
    HolomorphicForm.moduleSheaf E X n ≅ (canonicalLine E X).moduleSheaf :=
  HolomorphicForm.topIso X b

example (m : ℤ) (U : Opens X)
    (s : ((canonicalLine E X).power m).sectionsOn U) (x : U) :
    (canonicalLineEquivOn E X m U s).val x = s.val x :=
  canonicalLineEquivOn_apply E X m U s x

example (U : Opens X) (s : (canonicalLine E X).sectionsOn U) (x : U) :
    (canonicalOpenEquiv E U s).val x = s.val x :=
  canonicalOpenEquiv_apply U s x

example {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] {f : X → Y}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) (x : X) :
    (jacobianPowerIso hf (-1)).hom.val x = mapJacobian E f x (f x) x ^ (-1 : ℤ) :=
  jacobianPowerIso_apply hf (-1) x

example {n : ℕ} (e e' : Module.Basis (Fin n) ℂ E)
    (U : Opens X) (w : sections E n U) (x : U) :
    (topSectionsEquiv e' U w).val x =
      e.det e' * (topSectionsEquiv e U w).val x :=
  topEquiv_change e e' (w.val x)

example {n : ℕ} (e e' : Module.Basis (Fin n) ℂ E)
    (q : ℕ) (z : moduleCohomology (HolomorphicForm.moduleSheaf E X n) q) :
    moduleCohomologyMap q (topIso X e').hom z =
      (e.det e') • moduleCohomologyMap q (topIso X e).hom z :=
  topIso_cohomology_change e e' q z
end
```

Use $\Omega_X^n$ for the [trace](#integrate-a-top-degree-class). To compare it with $K_X$, `HolomorphicForm.topIso X e` evaluates a top form on an ordered basis `e`. The last two examples give the same determinant factor on sections and on cohomology. With values in a line $L$, `coefficientLineIso_formTensor` gives $\omega_x(e)b(x)$ for $\omega\otimes b$ in $K_X\otimes L$.

## Integrate a top-degree class

On a compact Hausdorff complex manifold of dimension $n$, the [Serre trace](ComplexGeometry/Sheaf/Duality/TopTrace.lean) takes a class in $H^n(X,\Omega_X^n)$ to a complex number. It uses the complex orientation. You can apply the trace to a class or integrate a representative of type $(n,n)$. All forms of this type are $\bar\partial$-closed. The last example shows that adding a $\bar\partial$-exact form does not change the integral.

```lean
example {n : ℕ} (d : Module.finrank ℂ E = n) :
    moduleCohomology (HolomorphicForm.moduleSheaf E X n) n →ₗ[ℂ] ℂ :=
  SerreDuality.topTrace E X d

example {n : ℕ} (d : Module.finrank ℂ E = n)
    (φ : FormComparison.typedForms E X n n) : ℂ :=
  SerreDuality.integralTopForm E X d φ

example {n : ℕ} (d : Module.finrank ℂ E = n) (φ ψ : FormComparison.typedForms E X n n)
    (h : φ - ψ ∈ HermitianMetric.delBarRange E X n n) :
    SerreDuality.integralTopForm E X d φ = SerreDuality.integralTopForm E X d ψ := by
  let f := SerreDuality.toTopCycle E X d
  have heq := typedDolbeaultClass_eq (φ := f φ) (ψ := f ψ) h
  simpa only [SerreDuality.topTrace_typedDolbeaultClass, f, SerreDuality.toTopCycle_apply]
    using congrArg (SerreDuality.topTrace E X d) heq
```

The [comparison with the canonical line](MainTheorems.md#serre-duality-on-compact-complex-manifolds) accounts for the determinant of a change of basis. No choice of linear coordinates or metric is an input to these examples.

For a compact connected curve, [compare the trace with residues](Conventions.md#compare-the-trace-with-residues) in two coordinate systems.

## Pair classes of complementary degrees

Suppose `N` is a sheaf of holomorphic modules with local frames of rank $r$. To evaluate the Serre pairing, supply a class of degree $q$ in `N` and a class of degree $\ell$ in $\Omega_X^n\otimes N^\vee$, where $n$ is the complex dimension. The proof `h` records the relation $q+\ell=n$. The duality isomorphism sends the first class to the functional obtained by fixing it in this pairing.

```lean
section
variable {n r q l : ℕ} (d : Module.finrank ℂ E = n)
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
  (hf : HolomorphicModule.HasLocalFrames N r) (h : q + l = n)

example (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    SerreDuality.topDualityEquiv E X d N hf h x y =
      SerreDuality.topPairing E X d N hf h x y :=
  SerreDuality.topDualityEquiv_apply E X d N hf h x y

example (x : moduleCohomology N q)
    (hx : ∀ y, SerreDuality.topPairing E X d N hf h x y = 0) : x = 0 := by
  apply (SerreDuality.topDualityEquiv E X d N hf h).injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  exact (SerreDuality.topDualityEquiv_apply E X d N hf h x y).trans (hx y)
end
```

In the second example, a class that pairs to zero with every class of the complementary degree vanishes. Neither example requires a choice of coordinates, a metric, or representatives.

## Evaluate the pairing on forms

Let $V$ be the bundle obtained from the local frames of `N`. Use a closed form `v` with values in $V$ and a closed form `w` with values in its dual. Contract the coefficients by evaluation, keeping `v` on the left. For $q+\ell=n$, the integral of $v\wedge w$ depends only on the two classes. Here is how to compute it and how to prove that it vanishes when the first class is zero.

```lean
section
open SerreDuality
variable {r q l : ℕ} (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
  (hf : HolomorphicModule.HasLocalFrames N r)
  (v : bundleDolbeaultCycles E X N hf 0 q)
  (w : dualBundleDolbeaultCycles E X N hf (Module.finrank ℂ E) l)

example (h : q + l = Module.finrank ℂ E) :
    bundleSerreIntegral E X N hf v w =
      topPairing E X rfl N hf h
        (bundleDolbeaultZeroEquiv E X N hf q (bundleDolbeaultClass E X N hf 0 q v))
        (dualBundleDolbeaultSheafEquiv E X N hf l
          (dualBundleDolbeaultClass E X N hf (Module.finrank ℂ E) l w)) :=
  (topPairing_bundleDolbeault E X N hf h v w).symm

example (h : q + l = Module.finrank ℂ E) :
    bundleSerreIntegral E X N hf v w =
      integralTopForm E X rfl (bundleEvaluationTopForm E X N hf h v w) :=
  bundleSerreIntegral_eq_integralTopForm E X N hf h v w

example (h : q + l = Module.finrank ℂ E) (hv : bundleDolbeaultClass E X N hf 0 q v = 0) :
    bundleSerreIntegral E X N hf v w = 0 := by
  rw [← topPairing_bundleDolbeault E X N hf h, hv, LinearEquiv.map_zero,
    LinearMap.map_zero, LinearMap.zero_apply]

example (hne : q + l ≠ Module.finrank ℂ E) :
    bundleSerreIntegral E X N hf v w = 0 :=
  bundleSerreIntegral_eq_zero E X N hf hne v w
end
```

The first equality uses the sheaf cohomology classes. The second uses the smooth top form obtained by evaluation. For an exact `v`, `bundleDolbeaultClass_eq_zero_iff` supplies `hv` in the third example. The last example covers degrees outside the pairing.

If you start with the dual sheaf `moduleDual N`, use `hf.moduleDual` for its local frames. The bundle recovered from those frames also gives classes in $H^\ell(X,\Omega_X^n\otimes N^\vee)$. The map `SerreDuality.dualBundleRecoveredEquiv E X N hf l` takes the class of `w` to this presentation. Its inverse takes a class in the other direction. These maps compare classes through sheaf cohomology.

## Recover a class for a line bundle

For a holomorphic line bundle `L`, use `L.hasLocalFrames` to supply local frames of rank one. Every linear functional on $H^0(X,\Omega_X^n\otimes L^\vee)$ comes from a unique class in $H^n(X,L)$. Apply the inverse of the duality isomorphism to find that class.

Three duality isomorphisms apply to $L$. They differ in the second input and in the sign. Here $q+\ell=n$, and $V^*$ is the space of linear functionals on $V$.

| Map | Domain and codomain | Value compared with `topDualityEquiv` | Linear coordinates |
|---|---|---|---|
| `SerreDuality.topDualityEquiv` | $H^q(X,L)\to H^\ell(X,\Omega_X^n\otimes L^\vee)^*$ | The same | None |
| `LineCocycle.serreCohomologyEquiv` | $H^q(X,L)\to H^\ell(X,\mathcal{H}om(L,K_X))^*$ | $(-1)^q$ | `e` |
| `LineCocycle.topCohomologyEquiv` | $H^n(X,L)\to H^0(X,\mathcal{H}om(L,K_X))^*$, written with sections | $(-1)^n$ | `e` |

The coordinates `e` identify the second inputs by evaluating top forms on a basis, and the signs compare the values on inputs identified in this way. `SerreDuality.serreDualityEquiv` is the version of the second map for a sheaf with local frames, with values in $K_X\otimes\mathcal F^\vee$ and the same sign. Use `topDualityEquiv` unless you need the canonical line. The first example below shows the type of the last map.

```lean
section
variable {n : ℕ} (d : Module.finrank ℂ E = n) {ι : Type*} (L : LineCocycle E X ι)

example (e : E ≃L[ℂ] (Fin n → ℂ)) :
    L.cohomology n ≃ₗ[ℂ] Module.Dual ℂ (L.homLine (canonicalLine E X)).sections :=
  L.topCohomologyEquiv e

example (f : Module.Dual ℂ (moduleCohomology
    (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) 0)) :
    ∃! x : L.cohomology n,
      SerreDuality.topDualityEquiv E X d L.moduleSheaf L.hasLocalFrames (Nat.add_zero n) x = f := by
  let D := SerreDuality.topDualityEquiv E X d L.moduleSheaf L.hasLocalFrames (Nat.add_zero n)
  exact ⟨D.symm f, D.apply_symm_apply f, fun x hx => D.injective (hx.trans (D.apply_symm_apply f).symm)⟩

example (e : E ≃L[ℂ] (Fin n → ℂ)) (x : L.cohomology n)
    (s : (L.homLine (canonicalLine E X)).sections) :
    L.topCohomologyEquiv e x s = (-1 : ℂ) ^ n *
      SerreDuality.topDualityEquiv E X d L.moduleSheaf L.hasLocalFrames (Nat.add_zero n) x
        ((SerreDuality.lineTopSectionsEquiv E X e L).symm s) :=
  SerreDuality.topCohomologyEquiv_eq_topDuality E X e L x s
end
```

The third example starts with a section `s` of $\mathcal{H}om(L,K_X)$. Choose coordinates `e` to evaluate top forms on a basis. Then `(SerreDuality.lineTopSectionsEquiv E X e L).symm s` recovers the class in $H^0(X,\Omega_X^n\otimes L^\vee)$. The [two evaluations](ComplexGeometry/Sheaf/Duality/LineTopPairing.lean) differ by the sign $(-1)^n$.

For the presentation by the canonical line, the dimension formula uses only the equality of the degrees. If you want a particular isomorphism to the dual of $H^\ell(X,\mathcal{H}om(L,K_X))$, `modelCoordinates E` supplies a fixed basis. This basis can be arbitrary even on $\mathbb C^n$.

```lean
section
variable {ι : Type*} (L : LineCocycle E X ι) {q l : ℕ} (h : q + l = Module.finrank ℂ E)

example : Module.finrank ℂ (L.cohomology q) =
    Module.finrank ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  L.finrank_serre h

example : L.cohomology q ≃ₗ[ℂ]
    Module.Dual ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  L.serreCohomologyEquiv (modelCoordinates E) h
end
```

Changing the basis can rescale the last map. For a normalization independent of the basis, keep the second input in $H^\ell(X,\Omega_X^n\otimes L^\vee)$ and use `topDualityEquiv`.

## Check the sign of the residue on the sphere

The principal part $dz/z$ at zero determines a class in $H^1(\mathbb P^1,K)$ with residue trace one. Transport it back to $H^1(\mathbb P^1,\Omega^1)$ to get an integral trace of $-2\pi i$. A cutoff $\rho(z)=\chi(|z|^2)$ gives a smooth representative of the **negative** of this class. In the affine chart the ordered vectors $(1,i)$ give the density $-2i\chi'(|z|^2)$. The form $-\bar\partial\rho\wedge dz/z$ therefore has integral $2\pi i$.

```lean
section
open Filter SerreDuality
open scoped RiemannSphere Topology

example :
    topTrace ℂ RiemannSphere (Module.finrank_self ℂ)
      ((curveTopCohomologyEquiv RiemannSphere 1).symm RiemannSphere.sphereLogClass) =
        -(2 * Real.pi * Complex.I) := by
  rw [topTrace_eq_serreTrace, LinearEquiv.apply_symm_apply,
    RiemannSphere.serreTrace_sphereLogClass, mul_one]

example (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    integralTopForm ℂ RiemannSphere (Module.finrank_self ℂ)
      (RiemannSphere.topLogForm χ hs h₀ h₁) = 2 * Real.pi * Complex.I := by
  have h := RiemannSphere.integralTopForm_topLogForm χ hs h₀ h₁
  rw [h]

example (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) (z : ℂ) :
    (RiemannSphere.topLogForm χ hs h₀ h₁).val.val (↑z : RiemannSphere) ![(1 : ℂ), Complex.I] =
      -2 * Complex.I * ((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [RiemannSphere.topLogForm_apply]
  simp only [map_one, Complex.conj_I, one_mul, mul_one, sub_neg_eq_add]
  ring
end
```

The hypotheses on $\chi$ make the form vanish near zero and near infinity. The identity `RiemannSphere.topLogForm_class_eq` expresses the class directly in terms of `sphereLogClass` and shows why all such cutoffs give the same cohomology class.

For a given linear coordinate `e`, import [TopLogFormCoordinates](ComplexGeometry/Curve/Sphere/Residue/TopLogFormCoordinates.lean) or the package root. Use `have h := RiemannSphere.topLogForm_class_coordinates e χ hs h₀ h₁` followed by `rw [h]` to compute the class on the canonical line. Stating the equality first lets Lean perform this rewrite within its default heartbeat limit.

The guide starts with `module`. If you use `import ComplexGeometry` in a file without `module` and the integral example times out, place `attribute [-instance] CommCStarAlgebra.toNormedCommRing` just after `section` in the sphere example. This lets Lean use the normed field structure used by the sphere charts.
