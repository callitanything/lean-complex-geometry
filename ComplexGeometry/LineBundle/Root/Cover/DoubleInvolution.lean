module

import ComplexGeometry.LineBundle.Root.Cover.FrameImage
public import ComplexGeometry.LineBundle.Root.Local

/-!
# The two points over the same base point of a square root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : (L.power (2 : ℕ)).sections}
  {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}

theorem exists_pair_involution :
    ∃ σ : L.Root s hn hs → L.Root s hn hs, IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ ∧
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧ ∀ x y, x.base = y.base ↔ x = y ∨ σ x = y := by
  let ζ : rootsOfUnity 2 ℂ := ⟨-1,by rw [mem_rootsOfUnity']; norm_num⟩
  have hz (x : L.Root s hn hs) : (ζ • x).value = -x.value := by
    rw [value_smul]
    exact neg_one_mul _
  have hσ : Involutive (fun x : L.Root s hn hs ↦ ζ • x) := by
    intro x
    exact Root.ext rfl (by rw [hz,hz,neg_neg])
  have hne (x : L.Root s hn hs) : ζ • x ≠ x := by
    intro he
    have hnz := hz x
    rw [he] at hnz
    have hv : (2 : ℂ) * x.value = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hnz
    exact x.value_ne_zero ((mul_eq_zero.mp hv).resolve_left (by norm_num))
  refine ⟨_,isLocalDiffeomorph_smul ζ,hσ,hne,fun x y ↦ ⟨fun h ↦ ?_,?_⟩⟩
  · have he : y.value ^ 2 = x.value ^ 2 := by rw [y.equation,x.equation,h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact Or.inl (Root.ext h he.symm)
    · exact Or.inr (Root.ext h ((hz x).trans he.symm))
  · rintro (rfl | rfl) <;> rfl

end ComplexGeometry.LineCocycle.Root
