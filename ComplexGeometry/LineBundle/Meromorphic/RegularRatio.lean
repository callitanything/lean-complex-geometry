module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Regular levels of the ratio away from the base locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M]
  (s t : H.sections)

theorem exists_regular_ratio_level :
    ∃ c : ℂ, ∀ x : M, s.val x ≠ 0 → t.val x = c * s.val x →
      Surjective (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x) := by
  let U : Opens M := ⟨_,isOpen_nonzero s⟩
  let f : M → ℂ := fun y ↦ t.val y / s.val y
  have hm (x : M) (hx : x ∈ U) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x :=
    H.contMDiffAt_div t s hx
  have hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : U → M)) :=
    fun y ↦ (hm y.val y.property).comp y contMDiff_subtypeVal.contMDiffAt
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨c,hc⟩ := (dense_regularValues_curve hf).nonempty
  refine ⟨c,fun x hx he ↦ ?_⟩
  let y : U := ⟨x,hx⟩
  have h := hc y ((div_eq_iff hx).mpr he)
  rw [mfderiv_comp y ((hm _ y.property).mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (n := ∞) (U := U) y).mdifferentiableAt (by simp))] at h
  intro z
  obtain ⟨v,hv⟩ := h z
  exact ⟨mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (Subtype.val : U → M) y v,hv⟩

end ComplexGeometry.LineCocycle
