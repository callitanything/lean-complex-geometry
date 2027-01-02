module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Canonical.Section.Pullback

/-!
# Chartwise Jacobians of maps between manifolds with a common model

Changes of target coordinates act on the left. Changes of source coordinates
act on the right in the opposite direction. Both formulas hold pointwise.
-/

@[expose] public noncomputable section

open Function Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

/-- The complex Jacobian of a map, computed in a fixed pair of charts. -/
def mapJacobian (φ : M → N) (p : M) (q : N) (x : M) : ℂ :=
  jacobian (chartAt E q ∘ φ ∘ (chartAt E p).symm) (chartAt E p x)

variable {E} {φ : M → N} {p r x : M} {q t : N}

private theorem chartMap_contMDiffAt
    (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hq : φ x ∈ (chartAt E q).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (chartAt E q ∘ φ ∘ (chartAt E p).symm) (chartAt E p x) := by
  have hp' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E p).symm (chartAt E p x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) ((chartAt E p).map_source hp)
  exact ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hq).comp x hφ).comp_of_eq
    hp' ((chartAt E p).left_inv hp)

theorem contMDiffAt_mapJacobian [FiniteDimensional ℂ E]
    (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hq : φ x ∈ (chartAt E q).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (mapJacobian E φ p q) x := by
  exact (contMDiffAt_jacobian (chartMap_contMDiffAt hφ hp hq)).comp x
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hp)

theorem mapJacobian_change_target
    (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hq : φ x ∈ (chartAt E q).source)
    (ht : φ x ∈ (chartAt E t).source) :
    mapJacobian E φ p q x = transition E q t (φ x) * mapJacobian E φ p t x := by
  have hpm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E p).symm (chartAt E p x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) ((chartAt E p).map_source hp)
  have h := jacobian_chart_change (p := q) (q := t)
    (hφ.comp_of_eq hpm ((chartAt E p).left_inv hp))
    (by simpa only [comp_apply, (chartAt E p).left_inv hp])
    (by simpa only [comp_apply, (chartAt E p).left_inv hp])
  simpa only [mapJacobian, comp_apply, (chartAt E p).left_inv hp] using h

theorem mapJacobian_change_source
    (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hr : x ∈ (chartAt E r).source)
    (hq : φ x ∈ (chartAt E q).source) :
    mapJacobian E φ p q x = mapJacobian E φ r q x * transition E r p x := by
  let P := chartAt E p
  let R := chartAt E r
  let T := R ∘ P.symm
  let G := chartAt E q ∘ φ ∘ R.symm
  have he : T (P x) = R x := congrArg R (P.left_inv hp)
  have hp' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ P.symm (P x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (P.map_source hp)
  have hT : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ T (P x) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas r) hr).comp_of_eq hp' (P.left_inv hp)
  have hG : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ G (T (P x)) := by
    rw [he]
    exact chartMap_contMDiffAt hφ hr hq
  have hloc : chartAt E q ∘ φ ∘ P.symm =ᶠ[𝓝 (P x)] G ∘ T := by
    have hs : P.symm (P x) ∈ R.source := by rw [P.left_inv hp]; exact hr
    filter_upwards [hp'.continuousAt.preimage_mem_nhds (R.open_source.mem_nhds hs)] with z hz
    exact (congrArg (chartAt E q ∘ φ) (R.left_inv hz)).symm
  have hj : mapJacobian E φ p q x = jacobian (G ∘ T) (P x) := by
    unfold mapJacobian jacobian
    rw [hloc.fderiv_eq]
  rw [hj, jacobian_comp (hG.mdifferentiableAt (by simp)).differentiableAt
    (hT.mdifferentiableAt (by simp)).differentiableAt, he]
  unfold transition
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

theorem mapJacobian_ne_zero (hφ : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hq : φ x ∈ (chartAt E q).source) :
    mapJacobian E φ p q x ≠ 0 := by
  let P := chartAt E p
  let ψ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) E M ∞ :=
    { toPartialEquiv := P.symm.toPartialEquiv
      open_source := P.open_target
      open_target := P.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm (x := p)
      contMDiffOn_invFun := contMDiffOn_chart (x := p) }
  have h : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ P.symm (P x) :=
    ψ.isLocalDiffeomorphAt _ _ _ (P.map_source hp)
  have hφ' : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ (P.symm (P x)) := by
    rw [P.left_inv hp]
    exact hφ
  apply jacobian_chart_ne_zero (p := q) (h.comp _ _ hφ')
  simpa only [comp_apply, P.left_inv hp] using hq

end ComplexGeometry
