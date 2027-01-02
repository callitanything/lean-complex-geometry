module

import ComplexGeometry.Sheaf.Finite.Cover.CoverPullback
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
import ComplexGeometry.Torus.Basic

/-!
# Detection of degree-one classes on the product cover of a bi-elliptic surface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance 100] productCharts

variable {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] {n m : ℕ} {d : BiellipticData n m}
  {π : d.Product → Y}
  [T2Space Y] [CompactSpace Y]

theorem BiellipticData.IsPresentation.injective_holomorphicFirstPullback
    (hπ : d.IsPresentation E π) (hc : IsCoveringMap π)
    (hd : ∀ y, Nat.card {x // π x = y} = n * m)
    (e : (EllipticQuotient d.fiber × EllipticQuotient d.base) ≃ₘ^∞⟮𝓘(ℂ, ℂ × ℂ),
        𝓘(ℂ, ℂ × ℂ)⟯ d.Product) :
    Injective (holomorphicCohomologyPullback (hπ.localDiffeomorph.contMDiff.comp e.contMDiff) 1) := by
  let : CompactSpace d.Product := compactSpace_complexTorus d.lattice
  have hπinj := injective_holomorphicFirstPullback_of_finite_cover
    hπ.localDiffeomorph hc (Nat.mul_pos (lt_trans Nat.zero_lt_one d.nontrivial) d.positive) hd
  have heinj : Injective (holomorphicCohomologyPullback e.contMDiff 1) := by
    intro x y hxy
    have h := congrArg (holomorphicCohomologyPullback e.symm.contMDiff 1) hxy
    rw [← holomorphicCohomologyPullback_comp e.contMDiff e.symm.contMDiff,
      ← holomorphicCohomologyPullback_comp e.contMDiff e.symm.contMDiff] at h
    have hid : e ∘ e.symm = id := funext e.apply_symm_apply
    simpa only [hid, holomorphicCohomologyPullback_id] using h
  intro x y hxy
  apply hπinj
  apply heinj
  rw [← holomorphicCohomologyPullback_comp hπ.localDiffeomorph.contMDiff e.contMDiff,
    ← holomorphicCohomologyPullback_comp hπ.localDiffeomorph.contMDiff e.contMDiff]
  exact hxy

end ComplexGeometry
