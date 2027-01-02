module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Simultaneous inverse branches between different complex model spaces
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y}
  (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p) (hc : IsCoveringMap p)
  {d : ℕ} (hd : 0 < d) (hcard : ∀ y, Nat.card {x : X // p x = y} = d)

include hp hc hd hcard in
theorem exists_local_sheets_models (y : Y) :
    ∃ (σ : Fin d → Y → X), (∀ i, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (σ i) y) ∧
      ∀ᶠ z in 𝓝 y, ∃ e : Fin d ≃ {x : X // p x = z}, ∀ i, (e i).val = σ i z := by
  classical
  let fiber := ↥(p ⁻¹' {y})
  have hcard' : Nat.card fiber = d := hcard y
  let : Nonempty fiber := (Nat.card_pos_iff.mp (hcard' ▸ hd)).1
  let : Finite fiber := (Nat.card_pos_iff.mp (hcard' ▸ hd)).2
  let a : Fin d ≃ fiber := (Finite.equivFinOfCardEq hcard').symm
  let T := (hc y).toTrivialization
  have hy : y ∈ T.baseSet := (hc y).mem_toTrivialization_baseSet
  let branch (i : Fin d) (z : Y) : X := T.toOpenPartialHomeomorph.symm (z, a i)
  let point (i : Fin d) : X := branch i y
  have hpoint (i : Fin d) : p (point i) = y := T.proj_symm_apply' hy
  let σ (i : Fin d) : Y → X := (hp (point i)).localInverse
  have hsmooth (i : Fin d) : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (σ i) y := by
    simpa only [← hpoint i] using (hp (point i)).contMDiffAt_localInverse
  have htarget (i : Fin d) : ∀ᶠ z in 𝓝 y, branch i z ∈ (hp (point i)).localInverse.target := by
    have hnear := (hp (point i)).localInverse.open_target.mem_nhds
      (hp (point i)).localInverse_mem_target
    exact (T.continuousAt_symm_prodMk_left hy).tendsto hnear
  refine ⟨σ, hsmooth, ?_⟩
  filter_upwards [Filter.eventually_all.mpr htarget, T.open_baseSet.mem_nhds hy] with z hz hzT
  let q : Fin d ≃ {x : X // p x = z} := a.trans (T.preimageSingletonHomeomorph hzT).toEquiv.symm
  refine ⟨q, ?_⟩
  intro i
  have hproj : p (branch i z) = z := T.proj_symm_apply' hzT
  have hleft := (hp (point i)).localInverse_left_inv (hz i)
  have hbranch : branch i z = σ i z := by
    simpa only [hproj, σ] using hleft.symm
  change ((T.preimageSingletonHomeomorph hzT).symm (a i)).val = σ i z
  simpa only [Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply] using hbranch

end ComplexGeometry
