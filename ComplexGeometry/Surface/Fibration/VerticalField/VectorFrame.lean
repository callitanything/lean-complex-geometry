module

public import Mathlib.Algebra.Module.Defs
public import ComplexGeometry.Algebra.AlternatingForm.WedgeReconstruction
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.EReal.Inv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector

/-!
# An invertible frame from the two coordinate differentials
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (p q : E →ₗ[ℂ] ℂ) (a b c d : ℂ)

/-- The two columns arising from a triangular change of a pair of minors. -/
def surfaceVectorFrame : ℂ × ℂ →L[ℂ] E :=
  let u := ContinuousLinearMap.fst ℂ ℂ ℂ
  let v := ContinuousLinearMap.snd ℂ ℂ ℂ
  d • (((b • u + a • v).smulRight (surfaceVector e p)) -
    ((c • v).smulRight (surfaceVector e q)))

omit [FiniteDimensional ℂ E] in
theorem surfaceVectorFrame_apply (x : ℂ × ℂ) :
    surfaceVectorFrame e p q a b c d x =
      d • ((b * x.1 + a * x.2) • surfaceVector e p - (c * x.2) • surfaceVector e q) := rfl

theorem bijective_surfaceVectorFrame (k : Basis (Fin 2) ℂ E)
    (hn : planeWedge k p q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Bijective (surfaceVectorFrame e p q a b c d) := by
  let L := (surfaceVectorFrame e p q a b c d).toLinearMap
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    change surfaceVectorFrame e p q a b c d x = 0 at hx
    rw [surfaceVectorFrame_apply,smul_eq_zero,or_iff_right hd,sub_eq_zero] at hx
    obtain ⟨h₁,h₂⟩ := surfaceVector_independent k e p q hn hx
    have h₂' := (mul_eq_zero.mp h₂).resolve_left hc
    rw [h₂',mul_zero,add_zero] at h₁
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left hb) h₂'
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ (ℂ × ℂ) = finrank ℂ E from e.symm.finrank_eq)).mp hi⟩

end ComplexGeometry
