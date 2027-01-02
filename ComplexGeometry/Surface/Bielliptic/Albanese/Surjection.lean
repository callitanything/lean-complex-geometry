module

import ComplexGeometry.Surface.Bielliptic.Albanese.Isogeny
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Surjections from a bi-elliptic surface to an elliptic curve are submersions
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsBiellipticSurface.surjective_mfderiv_of_surjective
    (h : IsBiellipticSurface E Y) {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
    {f : Y → EllipticQuotient K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hs : Surjective f) (y : Y) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f y) := by
  let : Infinite (EllipticQuotient K) := infinite_curve (EllipticQuotient K)
  obtain ⟨u, v, huv⟩ := exists_pair_ne (EllipticQuotient K)
  obtain ⟨x, rfl⟩ := hs u
  obtain ⟨z, rfl⟩ := hs v
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd⟩ :=
    h.exists_isogeny_factorization hf ⟨x, z, huv⟩
  exact hd y

end ComplexGeometry
