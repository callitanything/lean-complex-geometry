module

public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Composition and stopping of sequences of blow-downs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type w}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]

variable {m n : ℕ} {p : X → Y} {q : Y → Z}

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) ∞ Z]
  [T2Space X] [T2Space Y] [T2Space Z] in
theorem IsPointBlowdown.comp_equiv (hq : IsPointBlowdown E q)
    (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) : IsPointBlowdown E (q ∘ φ) := by
  obtain ⟨e,a,ψ,h⟩ := hq
  exact ⟨e,a,φ.trans ψ,fun x ↦ h (φ x)⟩

namespace IsBlowdownSequence

theorem comp_equiv (hq : IsBlowdownSequence E n q)
    (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) : IsBlowdownSequence E n (q ∘ φ) := by
  cases hq with
  | equiv ψ => exact .equiv (φ.trans ψ)
  | step hp ht =>
    have h := IsBlowdownSequence.step (hp.comp_equiv φ) ht
    exact h

theorem comp (hq : IsBlowdownSequence E n q) (hp : IsBlowdownSequence E m p) :
    IsBlowdownSequence E (n+m) (q ∘ p) := by
  induction hp generalizing Z with
  | equiv φ => exact hq.comp_equiv φ
  | step hf _ ih =>
    have h := IsBlowdownSequence.step hf (ih hq)
    exact h

theorem exists_equiv_of_zero (h : IsBlowdownSequence E 0 p) :
    ∃ φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, (φ : X → Y) = p := by
  cases h with
  | equiv φ => exact ⟨φ,rfl⟩

theorem length_eq_zero_of_minimal (h : IsBlowdownSequence E n p) (hx : IsMinimalSurface E X) :
    n = 0 := by
  cases h with
  | equiv _ => rfl
  | step hf _ => exact (hf.not_minimal hx).elim

theorem exists_equiv_of_minimal (h : IsBlowdownSequence E n p) (hx : IsMinimalSurface E X) :
    ∃ φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, (φ : X → Y) = p :=
  (show IsBlowdownSequence E 0 p from (h.length_eq_zero_of_minimal hx) ▸ h).exists_equiv_of_zero

end IsBlowdownSequence

end ComplexGeometry
