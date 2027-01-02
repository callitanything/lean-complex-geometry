module

import ComplexGeometry.Surface.Blowup.Transform.CommonArc
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import ComplexGeometry.Curve.Germ.ProductOrders
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Additivity of point multiplicity on complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere PointBlowup
open scoped RiemannSphere

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (e : E ≃L[ℂ] ℂ × ℂ) (s : L.sections) (t : K.sections) (a : X)

include e in
theorem multiplicityAt_tensorSections :
    (L.tensor K).multiplicityAt (L.tensorSections K s t) a =
      L.multiplicityAt s a + K.multiplicityAt t a := by
  apply le_antisymm
  · obtain ⟨c,rfl,hc,hs,ht⟩ := exists_common_arc e s t a
    rw [← hs,← ht,← orderAlong_tensorSections s t hc]
    exact multiplicityAt_le_orderAlong _ hc
  · obtain ⟨c,rfl,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt (L.tensorSections K s t) a
    rw [← ho,orderAlong_tensorSections s t hc]
    exact add_le_add (multiplicityAt_le_orderAlong _ hc) (multiplicityAt_le_orderAlong _ hc)

include e in
theorem multiplicityAt_mapSections (u : L.Hom K) :
    K.multiplicityAt (u.mapSections s) a =
      (L.homLine K).multiplicityAt u a + L.multiplicityAt s a := by
  apply le_antisymm _ (multiplicityAt_mapSections_ge u s a)
  obtain ⟨c,rfl,hc,hu,hs⟩ := exists_common_arc e u s a
  rw [← hu,← hs,← orderAlong_mapSections u s hc]
  exact multiplicityAt_le_orderAlong _ hc

end LineCocycle

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem multiplicityAt_totalTransform (p : PointBlowup e a) :
    (L.pullback (contMDiff_blowdown e a)).multiplicityAt (totalTransform e a s) p =
      (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) p +
      L.multiplicityAt s a *
        (exceptionalLine e a).multiplicityAt (exceptionalSection e a) p := by
  have hm := multiplicityAt_mapSections e
    ((exceptionalLine e a).powSection (exceptionalSection e a) (L.multiplicityAt s a).toNat)
    p (exists_quotient e a s hs).choose
  rw [(exists_quotient e a s hs).choose_spec.1,multiplicityAt_powSection,ENat.natCast_toNat hs] at hm
  exact hm

theorem multiplicityAt_totalTransform_exceptional (b : RiemannSphere) :
    (L.pullback (contMDiff_blowdown e a)).multiplicityAt
      (totalTransform e a s) (exceptional e a b) =
    (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) (exceptional e a b) +
      L.multiplicityAt s a := by
  have hD := isDefiningSection_exceptional e a
  have hz := (hD.zero_iff _).mpr (mem_range_self b)
  rw [multiplicityAt_totalTransform e a s hs,
    (multiplicityAt_eq_one_iff e.toLinearEquiv hz).mpr (hD.transverse _ hz),mul_one]

end PointBlowup

end ComplexGeometry
