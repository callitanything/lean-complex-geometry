module

public import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# A member of a pencil of holomorphic one-forms with a zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {α β : holomorphicOneForms E X} (e : Basis (Fin 2) ℂ E)

/-- At a zero of the determinant a constant linear combination vanishes.
One can keep one of the original forms as a second argument. -/
theorem exists_combination_at_wedge_zero (h : wedge e α β ≠ 0)
    {x : X} (hx : (wedge e α β).val x = 0) :
    ∃ (a b : ℂ) (γ : holomorphicOneForms E X),
      (a • α + b • β).val x = 0 ∧ (γ = α ∨ γ = β) ∧ wedge e (a • α + b • β) γ ≠ 0 := by
  by_cases hα : α.val x = 0
  · exact ⟨1,0,β,by simpa using hα,Or.inr rfl,by simpa using h⟩
  obtain ⟨v,hv⟩ : ∃ v, α.val x v ≠ 0 := by
    by_contra! hn
    exact hα (ContinuousLinearMap.ext fun w ↦ hn w)
  have he := (planeWedge_eq_zero_iff e (α.val x).toLinearMap (β.val x).toLinearMap).mp hx
  refine ⟨-β.val x v,α.val x v,α,?_,Or.inl rfl,?_⟩
  · ext w
    change -β.val x v * α.val x w + α.val x v * β.val x w = 0
    rw [show α.val x v * β.val x w = α.val x w * β.val x v from he v w]
    ring
  · rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,wedge_self,smul_zero,zero_add,wedge_swap]
    exact smul_ne_zero hv (neg_ne_zero.mpr h)

theorem exists_zero_combination (h : wedge e α β ≠ 0)
    (hK : ¬ ((canonicalLine E X).power 1).IsTrivial) :
    ∃ (a b : ℂ) (γ : holomorphicOneForms E X),
      (∃ x, (a • α + b • β).val x = 0) ∧ wedge e (a • α + b • β) γ ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, (wedge e α β).val x = 0 := by
    by_contra! hn
    exact hK ⟨wedge e α β,hn⟩
  obtain ⟨a,b,γ,hz,_,hw⟩ := exists_combination_at_wedge_zero e h hx
  exact ⟨a,b,γ,⟨x,hz⟩,hw⟩

end ComplexGeometry.holomorphicOneForms
