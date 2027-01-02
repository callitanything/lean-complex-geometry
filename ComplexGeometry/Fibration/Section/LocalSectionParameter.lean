module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A local section in a fiber parameter and uniqueness of its graph
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]

theorem exists_section_parameter {q : ℂ × B → X} {σ : B → X} {p : X → B} {t : ℂ} {b : B}
    (hq : IsLocalDiffeomorphAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞ q (t,b))
    (hp : ∀ᶠ z in 𝓝 (t,b), p (q z) = z.2)
    (hσ : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ σ c ∧ p (σ c) = c)
    (he : q (t,b) = σ b) :
    ∃ g : B → ℂ, g b = t ∧
      (∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ g c ∧ q (g c,c) = σ c) ∧
      ∀ᶠ z in 𝓝 (t,b), q z = σ z.2 → z.1 = g z.2 := by
  let k := hq.localInverse ∘ σ
  have hk : k b = (t,b) := by
    rw [show k b = hq.localInverse (σ b) from rfl,← he]
    exact hq.localInverse_left_inv hq.localInverse_mem_target
  have hs : σ b ∈ hq.localInverse.source := he ▸ hq.localInverse_mem_source
  have htk : Tendsto k (𝓝 b) (𝓝 (t,b)) := by
    rw [← hk]
    exact ((hq.localInverse.isLocalDiffeomorphAt _ _ _ hs).contMDiffAt.comp
      b hσ.self_of_nhds.1).continuousAt
  refine ⟨Prod.fst ∘ k,congrArg Prod.fst hk,?_,?_⟩
  · filter_upwards [hσ,htk.eventually hp,hσ.self_of_nhds.1.continuousAt.eventually
      (hq.localInverse.open_source.eventually_mem hs)] with c hc hpc hsc
    have hkc : q (k c) = σ c := hq.localInverse_right_inv hsc
    have hc' : (k c).2 = c := hpc.symm.trans ((congrArg p hkc).trans hc.2)
    refine ⟨contMDiff_fst.contMDiffAt.comp c
      ((hq.localInverse.isLocalDiffeomorphAt _ _ _ hsc).contMDiffAt.comp c hc.1),?_⟩
    change q ((k c).1,c) = σ c
    exact (congrArg q (show ((k c).1,c) = k c from Prod.ext rfl hc'.symm)).trans hkc
  · filter_upwards [hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target] with z hz
    intro h
    exact congrArg Prod.fst ((hq.localInverse_left_inv hz).symm.trans (congrArg hq.localInverse h))

end ComplexGeometry
