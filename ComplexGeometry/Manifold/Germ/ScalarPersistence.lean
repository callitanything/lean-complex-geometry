module

public import ComplexGeometry.Manifold.Germ.GermPersistence
public import ComplexGeometry.Manifold.Germ.ScalarGerm

/-!
# Persistence of the zero germ test on a fixed open set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {U : Opens M} {x : M}

theorem eventually_ofOpen_eq_zero_iff (hx : x ∈ U) (f : HolomorphicFunction E U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, ofOpen E hy f = 0 ↔ ofOpen E hx f = 0 := by
  by_cases h : ofOpen E hx f = 0
  · have he := (ofFun_eq_zero_iff (contMDiffAt_extend f hx)).mp h
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact fun hyU ↦ iff_of_true ((ofFun_eq_zero_iff (contMDiffAt_extend f hyU)).mpr hy) h
  · filter_upwards [eventually_ne_zero_ofFun (contMDiffAt_extend f hx) h] with y hy
    obtain ⟨_,hn⟩ := hy
    exact fun _ ↦ iff_of_false hn h

end ComplexGeometry.holomorphicGerms
