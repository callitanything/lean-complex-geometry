module

public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Nontriviality of a complex line modulo a discrete group
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

theorem nontrivial_ellipticQuotient :
    Nontrivial (EllipticQuotient L) := by
  have hlocal := isLocalDiffeomorph_translationProjection L (0 : ℂ)
  have hh : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
      hlocal.localInverse (translationProjection L z) = z ∧ z ≠ 0 := by
    filter_upwards [hlocal.localInverse_eventuallyEq_left.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hn
    exact ⟨hz, hn⟩
  obtain ⟨z, hz, hne⟩ := hh.exists
  refine ⟨⟨translationProjection L z, translationProjection L 0, ?_⟩⟩
  intro he
  apply hne
  calc
    z = hlocal.localInverse (translationProjection L z) := hz.symm
    _ = hlocal.localInverse (translationProjection L 0) := congrArg _ he
    _ = 0 := hlocal.localInverse_left_inv hlocal.localInverse_mem_target

end ComplexGeometry
