module

import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityBound
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A disc simultaneously realizing two multiplicities on a surface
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

theorem orderAlong_of_transverse_lift (hs : L.multiplicityAt s a ≠ ⊤)
    {c : ℂ → PointBlowup e a} (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0)
    (ho : (exceptionalLine e a).orderAlong (exceptionalSection e a) c = 1)
    (hz : (strictTransform e a s hs).val (c 0) ≠ 0) :
    L.orderAlong s (blowdown e a ∘ c) = L.multiplicityAt s a := by
  rw [orderAlong_strictTransform e a s hs hc,(orderAlong_eq_zero hc).mpr hz,ho,mul_one,zero_add]

include e in
theorem exists_common_arc :
    ∃ c : ℂ → X, c 0 = a ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧
      L.orderAlong s c = L.multiplicityAt s a ∧ K.orderAlong t c = K.multiplicityAt t a := by
  by_cases hs : L.multiplicityAt s a = ⊤
  · obtain ⟨c,rfl,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt t a
    exact ⟨c,rfl,hc,le_antisymm (hs.symm ▸ le_top) (multiplicityAt_le_orderAlong s hc),ho⟩
  by_cases ht : K.multiplicityAt t a = ⊤
  · obtain ⟨c,rfl,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt s a
    exact ⟨c,rfl,hc,ho,le_antisymm (ht.symm ▸ le_top) (multiplicityAt_le_orderAlong t hc)⟩
  obtain ⟨b,hb⟩ := ((finite_tangent_directions e a s hs).union
    (finite_tangent_directions e a t ht)).exists_notMem
  have hD := isDefiningSection_exceptional e a
  have hz := (hD.zero_iff _).mpr (mem_range_self b)
  obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_one e.toLinearEquiv hz (hD.transverse _ hz)
  refine ⟨blowdown e a ∘ c, by rw [comp_apply,h0]; rfl, (contMDiff_blowdown e a _).comp 0 hc,
    orderAlong_of_transverse_lift e s a hs hc ho ?_,
    orderAlong_of_transverse_lift e t a ht hc ho ?_⟩
  · rw [h0]
    exact fun h ↦ hb (Or.inl h)
  · rw [h0]
    exact fun h ↦ hb (Or.inr h)

end LineCocycle

end ComplexGeometry
