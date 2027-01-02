module

import ComplexGeometry.LineBundle.Cohomology.ComposeComparison
import ComplexGeometry.LineBundle.Cohomology.EquivPullback
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import ComplexGeometry.LineBundle.Cohomology.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Comparison for a sequence of point blowdowns
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open PointBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {n : ℕ} {p : X → Y} {ι : Type*}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem IsPointBlowdown.exists_cohomologyEquiv
    (h : IsPointBlowdown E p) (L : LineCocycle E Y ι) :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback h.isModificationOffFinite.holomorphic).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback h.isModificationOffFinite.holomorphic).cohomologyZero (e 0 x) =
          L.pullbackSections h.isModificationOffFinite.holomorphic (L.cohomologyZero x) := by
  obtain ⟨e,a,φ,hφ⟩ := h
  obtain rfl := show p = blowdown e a ∘ φ from (funext hφ).symm
  exact L.exists_cohomologyEquiv_comp (contMDiff_blowdown e a) φ.contMDiff
    ⟨cohomologyEquiv e a L,cohomologyEquiv_zero e a L⟩
    ((L.pullback (contMDiff_blowdown e a)).exists_cohomologyEquiv_of_equiv φ)

/-- The equivalences can be chosen to act by pullback in degree zero.
No compactness is required. -/
theorem IsBlowdownSequence.exists_cohomologyEquiv
    (h : IsBlowdownSequence E n p) (L : LineCocycle E Y ι) :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback h.holomorphic).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback h.holomorphic).cohomologyZero (e 0 x) = L.pullbackSections h.holomorphic (L.cohomologyZero x) := by
  induction h with
  | equiv φ => exact L.exists_cohomologyEquiv_of_equiv φ
  | step hp hq ih =>
    exact L.exists_cohomologyEquiv_comp hq.holomorphic hp.isModificationOffFinite.holomorphic
      (ih L) (hp.exists_cohomologyEquiv _)

end ComplexGeometry
