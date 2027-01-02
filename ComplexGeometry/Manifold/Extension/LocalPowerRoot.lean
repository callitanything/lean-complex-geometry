module

import ComplexGeometry.Manifold.Extension.RootRegularity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# A local holomorphic root of a nonzero function
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B] {b : B}

theorem exists_local_power_root {g : B → ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g c) (hn : g b ≠ 0) :
    ∃ a : B → ℂ, ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a c ∧ a c ≠ 0 ∧
      a c ^ m = g c := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (g b) hm
  have hne : z ≠ 0 := fun e ↦ hn (by rw [← hz,e,zero_pow hm.ne'])
  have h := isLocalDiffeomorphAt_pow hne hm
  have hs : g b ∈ h.localInverse.source := hz ▸ h.localInverse_mem_source
  refine ⟨h.localInverse ∘ g,?_⟩
  have hc := hg.self_of_nhds.continuousAt
  filter_upwards [hg,hc.eventually (h.localInverse.open_source.eventually_mem hs),
    hc.eventually_ne hn] with c hd hu hv
  have he : h.localInverse (g c) ^ m = g c := h.localInverse_right_inv hu
  refine ⟨(h.localInverse.isLocalDiffeomorphAt _ _ _ hu).contMDiffAt.comp c hd,?_,he⟩
  exact fun e ↦ hv (he.symm.trans (by rw [show h.localInverse (g c) = 0 from e,zero_pow hm.ne']))

end ComplexGeometry
