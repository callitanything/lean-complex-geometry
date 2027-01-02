module

import ComplexGeometry.Surface.Blowup.Transform.StrictIntersection
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.Transform.StrictCoefficient

/-!
# A single blowup resolves a pencil of square one with a simple base point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  (e : E ≃L[ℂ] ℂ × ℂ) (a : M)

include e in
omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem multiplicities_of_simple_basePoint (hz : commonZeros s t = {a})
    (hi : Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    H.multiplicityAt s a = 1 ∧ H.multiplicityAt t a = 1 := by
  have hx : a ∈ commonZeros s t := hz.symm ▸ mem_singleton _
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod,finrank_eq_two e])).mp hi
  refine ⟨(multiplicityAt_eq_one_iff e.toLinearEquiv hx.1).mpr ?_,
    (multiplicityAt_eq_one_iff e.toLinearEquiv hx.2).mpr ?_⟩
  · intro z
    obtain ⟨v,hv⟩ := hj (z,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  · intro z
    obtain ⟨v,hv⟩ := hj (0,z)
    exact ⟨v,congrArg Prod.snd hv⟩

theorem exists_free_transform_of_simple_basePoint
    (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hz : commonZeros s t = {a})
    (hi : Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    ∃ u v : (transformLine e a H 1).sections, commonZeros u v = ∅ ∧
      (∀ x, u.val x * (exceptionalSection e a).val x = s.val (blowdown e a x)) ∧
      (∀ x, v.val x * (exceptionalSection e a).val x = t.val (blowdown e a x)) := by
  obtain ⟨hs,ht⟩ := multiplicities_of_simple_basePoint e a hz hi
  have hs' : H.multiplicityAt s a ≠ ⊤ := by rw [hs]; simp
  have ht' : H.multiplicityAt t a ≠ ⊤ := by rw [ht]; simp
  have hf : (commonZeros s t).Finite := by rw [hz]; exact finite_singleton _
  have hf' := finite_commonZeros_strict_strict e a hs' ht' hf
  have hd := dense_nonzero (strictTransform_ne_zero e a s hs')
  have hn : (H.multiplicityAt s a).toNat = 1 := by rw [hs]; rfl
  have hm : (H.multiplicityAt t a).toNat = 1 := by rw [ht]; rfl
  have h₀ := (intersectionNumber_eq_zero_iff (finrank_eq_two e) hd hf').mp (by
    rw [intersectionNumber_transformLine,hu,hn,hm]
    norm_num)
  have hh : ∃ (u : (strictTransformLine e a s).sections) (v : (strictTransformLine e a t).sections),
      commonZeros u v = ∅ ∧
      (∀ x, u.val x * (exceptionalSection e a).val x = s.val (blowdown e a x)) ∧
      (∀ x, v.val x * (exceptionalSection e a).val x = t.val (blowdown e a x)) := by
    refine ⟨_,_,h₀,fun x ↦ ?_,fun x ↦ ?_⟩
    · simpa only [hn,pow_one] using strictTransform_mul e a s hs' x
    · simpa only [hm,pow_one] using strictTransform_mul e a t ht' x
  unfold strictTransformLine at hh
  rw [hn,hm] at hh
  exact hh

end ComplexGeometry.PointBlowup
