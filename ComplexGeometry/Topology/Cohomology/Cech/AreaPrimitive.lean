module

import ComplexGeometry.Topology.Cohomology.Cech.CupPrimitive
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Topology.Cohomology.Cech.EdgePrimitive

/-!
# The real correction for the area of a complex singular cocycle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate

variable {X : Type} [TopologicalSpace X]
  (a : SC (G := ℂ) (singularSet X) 1) (w : Cochain (singularSet X) ℝ 1)
  (hw : ∀ s, differential (singularSet X) ℝ 1 w s =
    (a.val ((singularSet X).δ 0 s) * conj (a.val ((singularSet X).δ 2 s))).im)

include hw

theorem corrected_area_closed {U : Set X} {g : X → ℂ} (hg : IsEdgePrimitiveOn U a.val g)
    (s : (singularSet X) _⦋2⦌) (hs : ∀ y, s.down.hom y ∈ U) :
    differential (singularSet X) ℝ 1
      (fun s ↦ w s - (a.val s * conj (g (edgeEquiv X s 0))).im) s = 0 := by
  have ha := hg ((singularSet X).δ 2 s) (fun _ ↦ hs _)
  have hb := congrFun (show differential (singularSet X) ℂ 1 a.val = 0 from a.property) s
  have h := hw s
  rw [differential_one_apply] at hb h ⊢
  simp only [Pi.zero_apply] at hb
  have hc : a.val ((singularSet X).δ 1 s) =
      a.val ((singularSet X).δ 0 s) + a.val ((singularSet X).δ 2 s) := by
    linear_combination -hb
  have h₀ : edgeEquiv X ((singularSet X).δ 1 s) 0 =
      edgeEquiv X ((singularSet X).δ 2 s) 0 := by
    rw [edgeEquiv_face, edgeEquiv_face, face_zero, face_zero]
    rfl
  have h₁ : edgeEquiv X ((singularSet X).δ 0 s) 0 =
      edgeEquiv X ((singularSet X).δ 2 s) 1 := by
    rw [edgeEquiv_face, edgeEquiv_face, face_zero, face_one]
    rfl
  dsimp only
  rw [h₀,h₁,hc,sub_eq_iff_eq_add.mp ha]
  simp only [map_add,mul_add,add_mul,Complex.add_im]
  linear_combination h

theorem exists_area_primitives (U : Set X) [ContractibleSpace U] :
    ∃ (g : X → ℂ) (l : X → ℝ), IsEdgePrimitiveOn U a.val g ∧
      IsEdgePrimitiveOn U (fun s ↦ w s - (a.val s * conj (g (edgeEquiv X s 0))).im) l := by
  obtain ⟨g,hg⟩ := exists_edgePrimitiveOn_of_closed U a.val fun s _ ↦
    congrFun (show differential (singularSet X) ℂ 1 a.val = 0 from a.property) s
  obtain ⟨l,hl⟩ := exists_edgePrimitiveOn_of_closed U _ (corrected_area_closed a w hw hg)
  exact ⟨g,l,hg,hl⟩

end ComplexGeometry.Singular
