module

import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownAway
public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import ComplexGeometry.Manifold.Modification.Comparison
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import ComplexGeometry.Surface.Contraction.Canonical
import ComplexGeometry.Surface.Contraction.Descent.MappingProperty
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Contractions of disjoint exceptional curves commute

The two composites have the same fibers. Descent across a finite set
identifies their targets by a unique biholomorphism.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace IsPointBlowdown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]

  {p : X → Y} {q : X → Z} (hp : IsPointBlowdown E p) (hq : IsPointBlowdown E q)
  {i j : RiemannSphere → X} (e : E ≃L[ℂ] ℂ × ℂ)
  (hi : ∀ x y, p x = p y ↔ x = y ∨ x ∈ range i ∧ y ∈ range i)
  (hj : ∀ x y, q x = q y ↔ x = y ∨ x ∈ range j ∧ y ∈ range j)

include hp hq hi hj

omit [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem existsUnique_equiv_of_same_curve [FiniteDimensional ℂ E] (h : range i = range j) :
    ∃! φ : Z ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, ∀ x, φ (q x) = p x := by
  apply hq.isModificationOffFinite.existsUnique_equiv hp.isModificationOffFinite
  intro x y
  rw [hi,hj,h]

omit [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem existsUnique_equiv_of_disjoint (h : Disjoint (range i) (range j))
    (A : Contraction e (p ∘ j)) (B : Contraction e (q ∘ i)) :
    ∃! φ : B.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ A.Space, ∀ x, φ (B.project (q x)) = A.project (p x) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  apply (B.isModificationOffFinite.comp hq.isModificationOffFinite).existsUnique_equiv
    (A.isModificationOffFinite.comp hp.isModificationOffFinite)
  intro x y
  simp only [comp_apply, A.project_eq_project, B.project_eq_project, hi, hj,
    mem_range_comp_iff_of_disjoint hi h, mem_range_comp_iff_of_disjoint hj h.symm]
  exact or_right_comm

omit [T2Space X] in
theorem exists_commuting_square (C : IsExceptionalCurveOfFirstKind E i)
    (D : IsExceptionalCurveOfFirstKind E j) (h : Disjoint (range i) (range j)) :
    ∃ (A : Contraction e (p ∘ j)) (B : Contraction e (q ∘ i)),
      ∃! φ : B.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ A.Space, ∀ x, φ (B.project (q x)) = A.project (p x) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  have hd := PointBlowup.finrank_eq_two e
  obtain ⟨A⟩ := Contraction.of_exceptional e (hp.exceptional_of_disjoint hi hd D h)
  obtain ⟨B⟩ := Contraction.of_exceptional e (hq.exceptional_of_disjoint hj hd C h.symm)
  exact ⟨A,B,hp.existsUnique_equiv_of_disjoint hq e hi hj h A B⟩

end IsPointBlowdown

end ComplexGeometry
