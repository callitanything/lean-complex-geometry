module

import ComplexGeometry.Topology.Cohomology.Rational.CupWitness
public import ANNS.ChapterI.SingularCohomologyLocal
public import ANNS.ChapterII.SingularEdgeUnion
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Primitives on edges inside a contractible subset
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- The values of `g` outside `U` are immaterial. No continuity of `g` is required. -/
def IsEdgePrimitiveOn (U : Set X) (a : Cochain (singularSet X) A 1) (g : X → A) : Prop :=
  ∀ s : (singularSet X) _⦋1⦌, (∀ y, s.down.hom y ∈ U) →
    g (edgeEquiv X s 1) - g (edgeEquiv X s 0) = a s

theorem exists_edgePrimitive [ContractibleSpace X] [IsDivisibleBy A ℕ]
    (a : SC (G := A) (singularSet X) 1) :
    ∃ g : X → A, ∀ s, g (edgeEquiv X s 1) - g (edgeEquiv X s 0) = a.val s := by
  let := singularCohomology_positive_of_contractible X A 1 one_ne_zero
  obtain ⟨u,hu⟩ := exists_cochain_of_ordinaryClass_zero a (Subsingleton.elim _ _)
  refine ⟨fun x ↦ u ((vertexEquiv X).symm x), fun s ↦ ?_⟩
  have h := congrFun hu s
  rw [differential_apply, Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at h
  dsimp only
  rw [← vertexEquiv_face_zero, ← vertexEquiv_face_one, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, sub_eq_add_neg]
  exact h

theorem exists_edgePrimitiveOn_of_closed [IsDivisibleBy A ℕ]
    (U : Set X) [ContractibleSpace U] (a : Cochain (singularSet X) A 1)
    (ha : ∀ s : (singularSet X) _⦋2⦌, (∀ y, s.down.hom y ∈ U) →
      differential (singularSet X) A 1 a s = 0) :
    ∃ g : X → A, IsEdgePrimitiveOn U a g := by
  classical
  let j : singularSet U ⟶ singularSet X :=
    TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U,X)))
  have hc : differential (singularSet U) A 1 (pullback A j 1 a) = 0 := by
    rw [← pullback_differential]
    exact funext fun s ↦ ha (j.app _ s) (fun y ↦ (s.down.hom y).property)
  obtain ⟨u,hu⟩ := exists_edgePrimitive (X := U) (A := A) ⟨_,hc⟩
  let g (x : X) := if hx : x ∈ U then u ⟨x,hx⟩ else 0
  refine ⟨g,fun s hs ↦ ?_⟩
  let c : C(unitInterval, U) :=
    ⟨fun r ↦ ⟨edgeEquiv X s r, hs _⟩, (edgeEquiv X s).continuous.subtype_mk _⟩
  let t := (edgeEquiv U).symm c
  have ht : j.app _ t = s := by
    apply (edgeEquiv X).injective
    ext x
    change (edgeEquiv U t x).val = edgeEquiv X s x
    rw [show edgeEquiv U t = c from (edgeEquiv U).apply_symm_apply _]
    rfl
  have hg (x : U) : g x = u x := dite_eq_left x.property
  rw [← ht]
  change g (edgeEquiv U t 1) - g (edgeEquiv U t 0) = _
  rw [hg,hg]
  exact hu t

end ComplexGeometry.Singular
