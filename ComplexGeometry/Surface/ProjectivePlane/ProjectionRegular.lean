module

import ComplexGeometry.Surface.ProjectivePlane.TransverseCoordinates
import ComplexGeometry.Surface.Blowup.Pencil.CriticalPoints
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.ProjectivePlane.Atlas
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Regularity of the projection from the blown-up plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle PointBlowup

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] {u : E ≃L[ℂ] ℂ × ℂ}
  (D : PencilResolution u (pencilCenter e) (coordinate e 1) (coordinate e 2))

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem differential_affine_snd_ne (i : Fin 3) {x : X} (hx : e x ∈ (affine i).source) :
    modelDifferential E ℂ (fun y ↦ (affine i (e y)).2) x ≠ 0 := by
  let f := affine i ∘ e
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ f x :=
    (e.isLocalDiffeomorph _).comp _ _ (isLocalDiffeomorphAt_affine i hx)
  have hs : Surjective (modelDifferential E (ℂ × ℂ) f x) :=
    (hf.mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨v,hv⟩ := hs (0,1)
  intro h
  have he := modelDifferential_linear_comp (ContinuousLinearMap.snd ℂ ℂ ℂ) hf.contMDiffAt v
  rw [hv] at he
  exact zero_ne_one ((DFunLike.congr_fun h v).symm.trans he)

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem coordinate_bracket_ne {x : X} (hx : x ≠ pencilCenter e) :
    sectionBracket (coordinate e 1) (coordinate e 2) x ≠ 0 := by
  by_cases h : (coordinate e 1).val x ≠ 0
  · rw [Ne,sectionBracket_zero_iff _ _ h,show
        (fun y ↦ (coordinate e 2).val y / (coordinate e 1).val y) =
        fun y ↦ (affine 1 (e y)).2 from funext (coordinate_ratio e 2 1)]
    exact differential_affine_snd_ne e 1 ((coordinate_ne_zero_iff e _ x).mp h)
  have h' : (coordinate e 2).val x ≠ 0 :=
    fun hz ↦ hx ((coordinate_common_iff e x).mp ⟨not_ne_iff.mp h,hz⟩)
  rw [Ne,sectionBracket_swap,neg_eq_zero,sectionBracket_zero_iff _ _ h',show
      (fun y ↦ (coordinate e 1).val y / (coordinate e 2).val y) =
      fun y ↦ (affine 2 (e y)).2 from funext (coordinate_ratio e 1 2)]
  exact differential_affine_snd_ne e 2 ((coordinate_ne_zero_iff e _ x).mp h')

/-- Regularity includes the exceptional divisor. -/
theorem submersion_coordinate_pencil (y : PointBlowup u (pencilCenter e)) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) D.projection y) := by
  change Surjective (modelDifferential E ℂ D.projection y)
  rw [LinearMap.surjective_iff_ne_zero]
  intro h
  obtain ⟨hx,hh⟩ := (D.critical_iff (commonZeros_coordinate e)).mp h
  exact coordinate_bracket_ne e hx hh

end ComplexGeometry.ProjectivePlane
