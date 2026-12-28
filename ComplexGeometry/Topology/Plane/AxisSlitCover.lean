module

public import ComplexGeometry.Topology.Plane.PlaneCover
public import ComplexGeometry.Topology.Plane.SlitPlane
public import ComplexGeometry.Topology.Plane.VerticalStrips

/-!
# Two slit charts on a plane punctured along a closed subset of an axis
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

private def subtypeInside {X : Type} [TopologicalSpace X] {S T : Set X}
    (h : S ⊆ T) : ↥{x : T | x.val ∈ S} ≃ₜ S where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Remove opposite rays through the deleted points. The intersection consists
of the strips between their vertical lines. -/
theorem nonempty_planeCover_axis {A : Set ℝ} (ha : IsClosed A)
    (b : ↥((A ×ˢ ({0} : Set ℝ))ᶜ : Set (ℝ × ℝ))) (hb : b.val.1 ∉ A) :
    Nonempty (PlaneCover b) := by
  let T : Set (ℝ × ℝ) := (A ×ˢ ({0} : Set ℝ))ᶜ
  let flip : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun p ↦ (p.1, -p.2)
    invFun := fun p ↦ (p.1, -p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let S : Set (ℝ × ℝ) := upperSlit A
  let R : Set (ℝ × ℝ) := flip ⁻¹' S
  have hS : S ⊆ T := by
    intro p hp
    simp only [S, upperSlit, mem_ofPred_eq] at hp
    simp only [T, mem_compl_iff, mem_prod, mem_singleton_iff]
    rcases hp with hp | hp
    · exact fun h ↦ hp h.1
    · intro h
      linarith [h.2]
  have hR : R ⊆ T := by
    intro p hp
    change p.1 ∉ A ∨ 0 < -p.2 at hp
    simp only [T, mem_compl_iff, mem_prod, mem_singleton_iff]
    rcases hp with hp | hp
    · exact fun h ↦ hp h.1
    · intro h
      linarith [h.2]
  let U : Set T := {x | x.val ∈ S}
  let V : Set T := {x | x.val ∈ R}
  have hinter : S ∩ R = {p : ℝ × ℝ | p.1 ∉ A} := by
    ext p
    change (p.1 ∉ A ∨ 0 < p.2) ∧ (p.1 ∉ A ∨ 0 < -p.2) ↔ p.1 ∉ A
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁ with h₁ | h₁
      · exact h₁
      rcases h₂ with h₂ | h₂
      · exact h₂
      · linarith
    · intro h; exact ⟨Or.inl h, Or.inl h⟩
  obtain ⟨chart⟩ := exists_homeomorph_upperSlit ha
  let eR : R ≃ₜ S := flip.subtype (fun _ ↦ Iff.rfl)
  let eI : ↥(U ∩ V) ≃ₜ ↥{p : ℝ × ℝ | p.1 ∉ A} :=
    (subtypeInside (inter_subset_left.trans hS)).trans (Homeomorph.setCongr hinter)
  refine ⟨{
    U := U
    V := V
    open_U := (isOpen_upperSlit ha).preimage continuous_subtypeVal
    open_V := ((isOpen_upperSlit ha).preimage flip.continuous).preimage continuous_subtypeVal
    cover := ?_
    mem_U := Or.inl hb
    mem_V := Or.inl hb
    left := (subtypeInside hS).trans chart
    right := ((subtypeInside hR).trans eR).trans chart
    contract := fun f ↦ homotopic_const_of_vertical_strips eI f }⟩
  ext ⟨⟨x,y⟩, hp⟩
  simp only [mem_union, mem_univ, iff_true]
  change (x ∉ A ∨ 0 < y) ∨ (x ∉ A ∨ 0 < -y)
  by_cases hx : x ∈ A
  · have hy : y ≠ 0 := by
      intro hy
      apply hp
      exact ⟨hx, hy⟩
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact Or.inr (Or.inr (neg_pos.mpr hy))
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inl hx)

end ComplexGeometry
