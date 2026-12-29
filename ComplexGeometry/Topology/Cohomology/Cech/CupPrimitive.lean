module

public import ComplexGeometry.Topology.Cohomology.Cech.EdgePrimitive

/-!
# A local primitive of the corrected cup cochain
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

variable {X : Type} [TopologicalSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

theorem differential_one_apply {A : Type} [AddCommGroup A]
    (v : Cochain (singularSet X) A 1) (s : (singularSet X) _⦋2⦌) :
    differential (singularSet X) A 1 v s =
      v ((singularSet X).δ 0 s) - v ((singularSet X).δ 1 s) + v ((singularSet X).δ 2 s) := by
  rw [differential_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_one_smul, even_two, Even.neg_one_pow, sub_eq_add_neg]

include hw

/-- Subtract the primitive of the first factor at the initial vertex
times the second factor. The resulting cochain is closed on the patch. -/
theorem corrected_cup_closed {U : Set X} {g : X → ℚ}
    (hg : IsEdgePrimitiveOn U a.val g)
    (s : (singularSet X) _⦋2⦌) (hs : ∀ y, s.down.hom y ∈ U) :
    differential (singularSet X) ℚ 1 (fun s ↦ w s - g (edgeEquiv X s 0) * b.val s) s = 0 := by
  have ha := hg ((singularSet X).δ 2 s) (fun _ ↦ hs _)
  have hb := congrFun (show differential (singularSet X) ℚ 1 b.val = 0 from b.property) s
  have h := hw s
  rw [differential_one_apply] at hb h ⊢
  simp only [Pi.zero_apply] at hb
  have h₀ : edgeEquiv X ((singularSet X).δ 1 s) 0 =
      edgeEquiv X ((singularSet X).δ 2 s) 0 := by
    rw [edgeEquiv_face, edgeEquiv_face, face_zero, face_zero]
    rfl
  have h₁ : edgeEquiv X ((singularSet X).δ 0 s) 0 =
      edgeEquiv X ((singularSet X).δ 2 s) 1 := by
    rw [edgeEquiv_face, edgeEquiv_face, face_zero, face_one]
    rfl
  dsimp only
  rw [h₀,h₁]
  linear_combination h - b.val ((singularSet X).δ 0 s) * ha -
    g (edgeEquiv X ((singularSet X).δ 2 s) 0) * hb

theorem exists_cup_primitives (U : Set X) [ContractibleSpace U] :
    ∃ g k l : X → ℚ, IsEdgePrimitiveOn U a.val g ∧ IsEdgePrimitiveOn U b.val k ∧
      IsEdgePrimitiveOn U (fun s ↦ w s - g (edgeEquiv X s 0) * b.val s) l := by
  obtain ⟨g,hg⟩ := exists_edgePrimitiveOn_of_closed U a.val fun s _ ↦
    congrFun (show differential (singularSet X) ℚ 1 a.val = 0 from a.property) s
  obtain ⟨k,hk⟩ := exists_edgePrimitiveOn_of_closed U b.val fun s _ ↦
    congrFun (show differential (singularSet X) ℚ 1 b.val = 0 from b.property) s
  obtain ⟨l,hl⟩ := exists_edgePrimitiveOn_of_closed U _ (corrected_cup_closed a b w hw hg)
  exact ⟨g,k,l,hg,hk,hl⟩

end ComplexGeometry.Singular
