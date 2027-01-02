module

public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# All local inverses at a fiber enumerate each nearby fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem HasLocalSheets.eventually_localInverse {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace E Y] {p : X → Y} {d : ℕ} (h : HasLocalSheets E p d)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (y : Y) :
    ∀ᶠ z in 𝓝 y, ∃ e : {x : X // p x = y} ≃ {x : X // p x = z},
      ∀ i, (e i).val = (hp i.val).localInverse z := by
  classical
  obtain ⟨U, σ, ho, hy, hs, he⟩ := h y
  obtain ⟨e₀, he₀⟩ := he y hy
  have hbranch (i : Fin d) : ∀ᶠ z in 𝓝 y,
      (hp (e₀ i).val).localInverse z = σ i z := by
    have hcont : ContinuousAt (σ i) y := (hs i ⟨y, hy⟩).contMDiffAt.continuousAt
    have ht : Tendsto (σ i) (𝓝 y) (𝓝 (e₀ i).val) := by
      simpa only [← he₀ i] using hcont.tendsto
    have hinv' : ∀ᶠ z in 𝓝 y, (hp (e₀ i).val).localInverse (p (σ i z)) = σ i z :=
      ht.eventually (hp (e₀ i).val).localInverse_eventuallyEq_left
    filter_upwards [hinv', ho.mem_nhds hy] with z hz hzU
    obtain ⟨ez, hez⟩ := he z hzU
    have hpσ : p (σ i z) = z := by rw [← hez i]; exact (ez i).property
    simpa only [hpσ] using hz
  filter_upwards [ho.mem_nhds hy, eventually_all.mpr hbranch] with z hz hbranches
  obtain ⟨ez, hez⟩ := he z hz
  refine ⟨e₀.symm.trans ez, ?_⟩
  intro i
  let j := e₀.symm i
  have hj : e₀ j = i := e₀.apply_symm_apply i
  change (ez j).val = (hp i.val).localInverse z
  rw [hez j, ← hbranches j, hj]

end ComplexGeometry
