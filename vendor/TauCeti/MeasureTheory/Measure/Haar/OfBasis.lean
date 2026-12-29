/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Haar/OfBasis.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The additive Haar measure of the standard basis

The additive Haar measure attached to a basis gives measure one to the parallelepiped the basis
spans. For the standard basis of `ι → ℝ` that parallelepiped is the unit cube, so the measure is
product Lebesgue measure. A general change of basis rescales its normalized Haar measure
by the inverse absolute determinant, while the linear equivalence sending one basis to another
carries the normalized Haar measure of the first to that of the second.

## Main results

* `Module.Basis.addHaar_basisFun` — the additive Haar measure of `Pi.basisFun ℝ ι` is `volume`.
* `Module.Basis.addHaar_singleton`, `Module.Basis.addHaar_finTwoProd` — the additive Haar measures
  of the standard bases of `ℝ` and `ℝ × ℝ` are `volume`.
* `Complex.addHaar_basisOneI` — the additive Haar measure of the basis `(1, i)` of `ℂ` is
  `volume`.
* `Module.Basis.addHaar_pi` — the additive Haar measure of a product basis `Pi.basis b` is the
  product of the additive Haar measures of the factors.
* `Module.Basis.addHaar_eq_dirac` — the additive Haar measure of a basis indexed by an empty type
  is the Dirac mass at `0`.
* `Module.Basis.setIntegral_addHaar_of_subsingleton` — on a subsingleton normed space, the set
  integral against `b.addHaar` over any nonempty set is evaluation at any point.
* `Module.Basis.addHaar_withDensity_eq_of_eq_abs_det_mul` — Haar measures weighted by densities
  that scale by the absolute determinant of a change of basis agree.
* `Module.Basis.setLIntegral_prod_of_addHaar_withDensity_eq` — a weighted Haar integral over a
  product set whose density factors in a product basis is the product of the factor integrals.
* `Module.Basis.measurePreserving_equiv` — the linear equivalence matching two bases carries the
  additive Haar measure of one to that of the other.
* `Module.Basis.setIntegral_addHaar_congr_measurableSpace` — set integrals against `b.addHaar` do
  not depend on the choice of Borel measurable-space instance.
* `ContinuousLinearEquiv.exists_map_restrict_preimage_eq_smul_addHaar` — a continuous linear
  equivalence onto a finite-dimensional space maps an additive Haar measure, restricted to
  preimages, to a fixed positive multiple of the restricted Haar measure of `Module.finBasis`.
* `TauCeti.EuclideanSpace.finBasisAddHaarFactor`,
  `TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume` — the Haar measure of
  `Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))` is the positive constant multiple
  `finBasisAddHaarFactor m` of Lebesgue `volume`.

## Attribution

`Module.Basis.measurePreserving_equiv` is adapted from the measure-preservation lemma for the chart
coordinate change in
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Module.Basis

/-- The additive Haar measure attached to the standard basis of `ι → ℝ` is product Lebesgue
measure, because the basis parallelepiped is the unit cube. -/
theorem addHaar_basisFun (ι : Type*) [Fintype ι] :
    (Pi.basisFun ℝ ι).addHaar = (volume : Measure (ι → ℝ)) := by
  rw [addHaar_def, parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

/-- The additive Haar measure attached to the standard basis of `ℝ`, indexed by any type with
exactly one element, is Lebesgue measure.

The `Fintype ι` instance is a separate argument, rather than the one derived from `Unique ι`, so
that the lemma rewrites `addHaar` whatever finiteness instance it carries (e.g. `Fin.fintype 1`). -/
@[simp]
theorem addHaar_singleton {ι : Type*} [Fintype ι] [Unique ι] :
    (Basis.singleton ι ℝ).addHaar = volume := by
  -- `addHaar` depends on the `Fintype` instance only up to `Subsingleton (Fintype ι)`.
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  rw [← OrthonormalBasis.toBasis_singleton]
  exact OrthonormalBasis.addHaar_eq_volume _

section ChangeBasis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

/-- A change of basis rescales its normalized Haar measure by the inverse absolute determinant. -/
theorem addHaar_eq_smul_of_basis (b b' : Basis ι ℝ E) :
    b'.addHaar = ENNReal.ofReal |(b.det b')⁻¹| • b.addHaar := by
  have := b.finiteDimensional_of_finite
  let e : E ≃ₗ[ℝ] E := b.equiv b' (Equiv.refl ι)
  have hmap : b.map e = b' := by
    ext i
    simp [e]
  have hdet : e.toLinearMap.det = b.det b' := by
    simpa only [e] using det_basis b' b
  calc
    b'.addHaar = Measure.map e.toContinuousLinearEquiv b.addHaar := by
      rw [b.map_addHaar, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, hmap]
    _ = _ := by
      simpa only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_toLinearMap, hdet] using
        Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar e.isUnit_det'.ne_zero

end ChangeBasis

section Prod

variable {E F ι ι' κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype ι] [Fintype ι'] [Fintype κ]

end Prod


section Equiv

variable {E F ι ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype ι] [Fintype ι']

end Equiv

end Module.Basis

/-- The additive Haar measure attached to the basis `(1, i)` of `ℂ` is Lebesgue measure. -/
theorem Complex.addHaar_basisOneI : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
  rw [← Complex.toBasis_orthonormalBasisOneI]
  exact Complex.orthonormalBasisOneI.addHaar_eq_volume

namespace TauCeti.EuclideanSpace

end TauCeti.EuclideanSpace

end
