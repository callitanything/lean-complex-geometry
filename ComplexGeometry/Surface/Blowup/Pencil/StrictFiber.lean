module

import ComplexGeometry.Surface.Blowup.Pencil.Members
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.Divisor.Equation.DivisorClosure
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Every fiber is the strict transform of a member
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

theorem exceptional_inter_fiber (b : RiemannSphere) :
    (range (exceptional e a) ∩ D.projection ⁻¹' {b}).Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨⟨x,rfl⟩,hx⟩ _ ⟨⟨y,rfl⟩,hy⟩
  have hx' : (D.projection ∘ exceptional e a) x = b := hx
  have hy' : (D.projection ∘ exceptional e a) y = b := hy
  rw [D.exceptional_degree_one.1.1 (hx'.trans hy'.symm)]

theorem exists_strict_member (b : RiemannSphere) :
    ∃ (u : H.sections) (w : (transformLine e a H 1).sections),
      u ≠ 0 ∧ w ≠ 0 ∧ u.val a = 0 ∧
      (∀ x, w.val x * (exceptionalSection e a).val x = u.val (blowdown e a x)) ∧
      {x | w.val x = 0} = D.projection ⁻¹' {b} ∧
      D.projection ⁻¹' {b} = strictTransformSet e a {x | u.val x = 0} := by
  obtain ⟨u,w,hw,hz⟩ := D.exists_member b
  have he : {x | w.val x = 0} = D.projection ⁻¹' {b} := Set.ext hz
  have hne : w ≠ 0 := by
    obtain ⟨c,hc⟩ := exists_ne b
    obtain ⟨x,rfl⟩ := D.surjective c
    exact fun hh ↦ hc ((hz x).mp (congrArg (fun v : (transformLine e a H 1).sections ↦
      v.val x) hh))
  have hu : u ≠ 0 := by
    intro hn
    apply hne
    apply eq_of_dense (isDefiningSection_exceptional e a).dense_ne_zero
    intro x hx
    exact (mul_eq_zero.mp ((hw x).trans (congrArg (fun v : H.sections ↦
      v.val (blowdown e a x)) hn))).resolve_right hx
  refine ⟨u,w,hu,hne,?_,hw,he,?_⟩
  · obtain ⟨x,hx⟩ := surjective_blowdown e a a
    rw [← hx,← hw,(exceptionalSection_zero_iff e a x).mpr hx,mul_zero]
  · have hf := D.exceptional_inter_fiber b
    rw [← he] at hf ⊢
    rw [zeroSet_closure_of_finite (finrank_eq_two e).ge hf]
    unfold strictTransformSet
    congr 1
    ext x
    rw [range_exceptional]
    change (w.val x = 0 ∧ blowdown e a x ≠ a) ↔
      u.val (blowdown e a x) = 0 ∧ blowdown e a x ≠ a
    rw [← hw,mul_eq_zero,exceptionalSection_zero_iff]
    tauto

end ComplexGeometry.PointBlowup.PencilResolution
