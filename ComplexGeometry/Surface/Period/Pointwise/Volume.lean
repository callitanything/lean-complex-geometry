module

import ComplexGeometry.Surface.Period.Pointwise.Orientation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import ComplexGeometry.Surface.Period.Pointwise.Trace

/-!
# The oriented square of a real two-form on a complex surface
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis
namespace Pointwise

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) 1 M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- The complex orientation of a complex surface, indexed by its real dimension four. -/
def surfaceOrientation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M] (h : finrank ℂ E = 2) :
    Manifold.Orientation 𝓘(ℝ,E) M (Fin 4) :=
  (complexManifoldOrientation E M).reindex (finCongr (by omega))

theorem orientation_at (h : finrank ℂ E = 2) (x : M) :
    (surfaceOrientation E M h).orientationAt x =
      Orientation.reindex ℝ E (finCongr (show 2 * finrank ℂ E = 4 by omega)) (complexOrientation E) := by
  rw [surfaceOrientation,Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  rfl

def surfaceSquare (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (β : RoughForm 𝓘(ℝ,E) M ℝ 2) : RoughForm 𝓘(ℝ,E) M ℝ 4 :=
  fun x ↦ wedgePow (β x) 2

theorem trace_integral [CompactSpace M] [T2Space M] (h : finrank ℂ E = 2)
    (β : RoughForm J M ℝ 2)
    (hw : ∀ x, Invariant (E:=E) (β x))
    (hs : IsSmoothForm J 0 (surfaceSquare E β))
    {ι : Type*} [Fintype ι] (e : ι → M → E)
    (he : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (ht : ∀ x, ∑ i, β x ![e i x,I • e i x] = 0)
    (hne : β ≠ 0) :
    integralTopForm (surfaceOrientation E M h) (surfaceSquare E β) < 0 := by
  let o := surfaceOrientation E M h
  let F := surfaceSquare E β
  have hn (x : M) (hx : β x ≠ 0) (c : Basis (Fin 4) ℝ (TangentSpace J x))
      (hc : c.orientation = o.orientationAt x) : F x c < 0 := by
    apply (hw x).square_negative_of_ne_zero (fun i ↦ e i x) (he x) (ht x) h hx
    exact hc.trans (orientation_at h x)
  have hp : 0 < integralTopForm o (-F) := by
    apply integralTopForm_pos o hs.neg (isClosed_tsupport _).isCompact
    · intro x c hc
      change 0 ≤ -(F x c)
      apply neg_nonneg.mpr
      by_cases hx : β x = 0
      · change wedgePow (β x) 2 c ≤ 0
        rw [hx,wedgePow_two_eq]
        simp
      exact (hn x hx c hc).le
    · have hh : ∃ x, β x ≠ 0 := by
        by_contra! hzero
        exact hne (funext hzero)
      obtain ⟨x,hx⟩ := hh
      let b := Module.finBasisOfFinrankEq ℂ E h
      let c := realBasis b
      have hc : c.orientation = o.orientationAt x :=
        (realBasis_orientation b h).trans (orientation_at h x).symm
      exact ⟨x,c,hc,neg_pos.mpr (hn x hx c hc)⟩
  rw [← neg_one_smul ℝ F,integralTopForm_smul,neg_one_mul] at hp
  exact neg_pos.mp hp

end Pointwise
end ComplexGeometry.SurfaceAnalysis
