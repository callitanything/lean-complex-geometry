module

import ComplexGeometry.Surface.Contraction.Canonical
import ComplexGeometry.Manifold.Modification.Comparison
public import ComplexGeometry.Surface.Contraction.Atlas
import ComplexGeometry.Manifold.Modification.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The holomorphic mapping property of a contraction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

theorem project_eq_project (x x' : X) :
    D.project x = D.project x' ↔ x = x' ∨ (x ∈ range i ∧ x' ∈ range i) :=
  PointCollapse.project_eq_project _

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem existsUnique_descend_iff {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ,F) ∞ Z]
    {f : X → Z} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) :
    (∃! g : D.Space → Z, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g ∧ g ∘ D.project = f) ↔
      ∀ x y, f (i x) = f (i y) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  constructor
  · rintro ⟨g,⟨_,rfl⟩,_⟩ x y
    simp only [comp_apply,D.project_curve]
  · intro h
    apply D.isModificationOffFinite.existsUnique_descend hf
    intro x y he
    rcases (D.project_eq_project x y).mp he with rfl | ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    · rfl
    · exact h a b

theorem existsUnique_equiv {e' : E ≃L[ℂ] ℂ × ℂ} {j : RiemannSphere → X}
    (D' : Contraction e' j) (h : range i = range j) :
    ∃! φ : D.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ D'.Space, ∀ x, φ (D.project x) = D'.project x := by
  let := e.symm.toLinearEquiv.finiteDimensional
  apply D.isModificationOffFinite.existsUnique_equiv D'.isModificationOffFinite
  intro x y
  rw [D.project_eq_project,D'.project_eq_project,h]

end Contraction

end ComplexGeometry
