module

public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.ProjectivePlane.Atlas

/-!
# A simple base point for the pencil of coordinate lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

theorem commonZeros_coordinate :
    commonZeros (coordinate e 1) (coordinate e 2) = {pencilCenter e} :=
  Set.ext (coordinate_common_iff e)

theorem coordinate_ne_zero (i : Fin 3) : coordinate e i ≠ 0 := by
  let x := e.symm ((affine i).symm 0)
  have hx : e x ∈ (affine i).source := by
    rw [show e x = _ from e.apply_symm_apply _]
    exact (affine i).map_target (by simp)
  exact fun h ↦ (coordinate_ne_zero_iff e i x).mpr hx
    (congrArg (fun s : (hyperplane.pullback e.contMDiff).sections ↦ s.val x) h)

theorem injective_coordinate_pair :
    Injective ((sectionDifferential (coordinate e 1) (pencilCenter e)).prod
      (sectionDifferential (coordinate e 2) (pencilCenter e))) := by
  let H := hyperplane.pullback e.contMDiff
  have hi : H.indexAt (pencilCenter e) = 0 :=
    (coordinate_at_center e _).mp ((coordinate_ne_zero_iff e _ _).mpr (H.mem_domain _))
  have h₀ : e (pencilCenter e) ∈ (affine 0).source :=
    (coordinate_ne_zero_iff e _ _).mp ((coordinate_at_center e 0).mpr rfl)
  let f := affine 0 ∘ e
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ f (pencilCenter e) :=
    (e.isLocalDiffeomorph _).comp _ _ (isLocalDiffeomorphAt_affine 0 h₀)
  have he :
      (sectionDifferential (coordinate e 1) (pencilCenter e)).prod
        (sectionDifferential (coordinate e 2) (pencilCenter e)) =
      modelDifferential E (ℂ × ℂ) f (pencilCenter e) := by
    have h₁ : H.coeff (coordinate e 1).val (H.indexAt (pencilCenter e)) =
        (ContinuousLinearMap.fst ℂ ℂ ℂ) ∘ f := by
      rw [hi]
      exact funext (coefficient_coordinate e 1 0)
    have h₂ : H.coeff (coordinate e 2).val (H.indexAt (pencilCenter e)) =
        (ContinuousLinearMap.snd ℂ ℂ ℂ) ∘ f := by
      rw [hi]
      exact funext (coefficient_coordinate e 2 0)
    apply LinearMap.ext
    intro v
    unfold sectionDifferential
    rw [h₁,h₂]
    exact Prod.ext (modelDifferential_linear_comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
      hf.contMDiffAt v) (modelDifferential_linear_comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
      hf.contMDiffAt v)
  rw [he]
  exact (hf.mfderivToContinuousLinearEquiv (by simp)).injective

end ComplexGeometry.ProjectivePlane
