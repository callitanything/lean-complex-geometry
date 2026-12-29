module

public import ComplexGeometry.Surface.OneForm.DeRham.Exterior

/-!
# Pullback of a plane one-form and its exterior derivative
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : Basis (Fin 2) ℂ E)

variable {α β : E → E →L[ℂ] ℂ} {x : E} {u : E → E}

theorem exterior_congr (h : α =ᶠ[𝓝 x] β) : exterior e α x = exterior e β x := by
  unfold exterior
  rw [h.fderiv_eq]

theorem exterior_pullback (hu : ContDiffAt ℂ ∞ u x) (hα : DifferentiableAt ℂ α (u x)) :
    exterior e (fun t ↦ (α (u t)).comp (fderiv ℂ u t)) x =
      LinearMap.det (fderiv ℂ u x).toLinearMap * exterior e α (u x) := by
  have h₁ := hu.differentiableAt (by simp)
  have h₂ := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  let P := fderiv ℂ u x
  have hdet : planeArea e (P (e 0)) (P (e 1)) = LinearMap.det P.toLinearMap := by
    have h := planeArea_map e P.toLinearMap (e 0) (e 1)
    simpa [planeArea,Basis.coord_apply] using h
  change exterior e (fun t ↦ ((α ∘ u) t).comp (fderiv ℂ u t)) x = _
  unfold exterior
  rw [fderiv_clm_comp (hα.comp x h₁) h₂, fderiv_comp x hα h₁]
  change α (u x) (fderiv ℂ (fderiv ℂ u) x (e 0) (e 1)) +
      fderiv ℂ α (u x) (P (e 0)) (P (e 1)) -
    (α (u x) (fderiv ℂ (fderiv ℂ u) x (e 1) (e 0)) +
      fderiv ℂ α (u x) (P (e 1)) (P (e 0))) = _
  rw [hsymm (e 0) (e 1), add_sub_add_left_eq_sub, skew e, hdet, mul_comm]

end ComplexGeometry.HolomorphicDeRham
