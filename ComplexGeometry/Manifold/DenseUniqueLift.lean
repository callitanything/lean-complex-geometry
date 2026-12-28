module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Gluing local holomorphic solutions unique on a dense subset
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem existsUnique_contMDiff_of_dense_unique {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N] [T2Space N]
    {R : M → N → Prop} {S : Set M} (hd : Dense S)
    (hu : ∀ x ∈ S, ∀ a b, R x a → R x b → a = b)
    (hl : ∀ x, ∃ v : M → N, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ v y ∧ R y (v y)) :
    ∃! v : M → N, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ v ∧ ∀ x, R x (v x) := by
  classical
  have huniq (x : M) (a b : M → N)
      (ha : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ a y ∧ R y (a y))
      (hb : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ b y ∧ R y (b y)) :
      a x = b x := by
    let : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[S] x)
      (ha.self_of_nhds.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hb.self_of_nhds.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ha,
      eventually_nhdsWithin_of_eventually_nhds hb, self_mem_nhdsWithin] with y hay hby hyS
    exact hu y hyS _ _ hay.2 hby.2
  choose g hg using hl
  let v : M → N := fun x ↦ g x x
  have hvlocal (x : M) : v =ᶠ[𝓝 x] g x := by
    filter_upwards [eventually_eventually_nhds.mpr (hg x)] with y hy
    exact huniq y (g y) (g x) (hg y) hy
  have hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ v := by
    intro x
    exact (hg x).self_of_nhds.1.congr_of_eventuallyEq (hvlocal x)
  have hvR : ∀ x, R x (v x) := by
    intro x
    exact (hg x).self_of_nhds.2
  refine ⟨v, ⟨hv, hvR⟩, ?_⟩
  intro w hw
  funext x
  have hw' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ w y ∧ R y (w y) :=
    Filter.Eventually.of_forall (fun y ↦ ⟨hw.1 y, hw.2 y⟩)
  exact huniq x w (g x) hw' (hg x)

end ComplexGeometry
