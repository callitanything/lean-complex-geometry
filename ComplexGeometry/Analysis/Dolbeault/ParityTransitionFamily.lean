module

public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition

/-! # Smooth families of even and odd coordinate changes -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical ContDiff Manifold

namespace ComplexGeometry.DolParityTransition

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (δ : ℕ)

/-- The transition from display `j` to display `i` is a continuous linear
isomorphism on each of the even and odd finite product models. -/
def fixedParityTransitionEquiv (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    Model n r δ ≃L[ℂ] Model n r δ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (productTransition (I := Fin (n+1)) b P 0 (degree δ) i j x)
    (productTransition (I := Fin (n+1)) b P 0 (degree δ) j i x)
    (by
      apply ContinuousLinearMap.ext
      intro v
      change productTransition (I := Fin (n+1)) b P 0 (degree δ) i j x
        (productTransition (I := Fin (n+1)) b P 0 (degree δ) j i x v) = v
      rw [productTransition_comp b P 0 (degree δ) i j i x hi hj hi,
        productTransition_self b P 0 (degree δ) i x hi])
    (by
      apply ContinuousLinearMap.ext
      intro v
      change productTransition (I := Fin (n+1)) b P 0 (degree δ) j i x
        (productTransition (I := Fin (n+1)) b P 0 (degree δ) i j x v) = v
      rw [productTransition_comp b P 0 (degree δ) j i j x hj hi hj,
        productTransition_self b P 0 (degree δ) j x hj])

/-- Both the transition and its inverse vary real smoothly on the overlap. -/
theorem parityTransition_smooth_both (i j : X) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,Model n r δ →L[ℂ] Model n r δ) ∞
      (productTransition (I := Fin (n+1)) b P 0 (degree δ) i j)
      (((fixedDisplay b P i).cut (fixedDisplay b P j).base).base : Set X) ∧
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,Model n r δ →L[ℂ] Model n r δ) ∞
      (productTransition (I := Fin (n+1)) b P 0 (degree δ) j i)
      (((fixedDisplay b P i).cut (fixedDisplay b P j).base).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  refine ⟨productTransition_smooth (I := Fin (n+1)) b P 0 (degree δ) i j, ?_⟩
  exact (productTransition_smooth (I := Fin (n+1)) b P 0 (degree δ) j i).mono fun x hx ↦ ⟨hx.2, hx.1⟩

/-- On the overlap the equivalence agrees with the parity-column isomorphism. -/
theorem fixedParityTransitionEquiv_parity {δ : ℕ} (hδ : δ < 2) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (w : Model n r δ) :
    parityCoordinates hδ (fixedParityTransitionEquiv b δ i j x hi hj w) =
      fixedDisplayParityEquiv b i j x hi hj δ (parityCoordinates hδ w) := by
  exact parityCoordinates_transition_equiv b hδ i j x hi hj w

end ComplexGeometry.DolParityTransition
