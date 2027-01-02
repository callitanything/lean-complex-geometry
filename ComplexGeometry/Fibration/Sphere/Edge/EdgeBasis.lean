module

import ComplexGeometry.Sheaf.DirectImage.Determinant.GlobalTupleBasis
import ComplexGeometry.Fibration.Sphere.Edge.FirstEdge
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Recovering the first cohomology of the total space from a global frame
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {I : Type} [Fintype I] {β : I → holomorphicCohomology E X 1}
  (hβ : HolomorphicModule.IsFreeTuple
    (fun i ↦ moduleCohomologyZero _ (holomorphicFirstEdge hp (β i))))

include hβ

theorem exists_basis_of_freeTuple_edge_sphere :
    ∃ b : Module.Basis I ℂ (holomorphicCohomology E X 1), ∀ i, b i = β i := by
  let e := LinearEquiv.ofBijective (holomorphicFirstEdge hp)
    (bijective_holomorphicFirstEdge_sphere hp hp.continuous.isProperMap hsurj hc)
  refine ⟨hβ.globalBasis.map e.symm, ?_⟩
  intro i
  change e.symm (hβ.globalBasis i) = β i
  rw [hβ.globalBasis_apply]
  exact e.symm_apply_apply (β i)

theorem finrank_of_freeTuple_edge_sphere :
    Module.finrank ℂ (holomorphicCohomology E X 1) = Fintype.card I := by
  obtain ⟨b, hb⟩ := exists_basis_of_freeTuple_edge_sphere hp hsurj hc hβ
  exact Module.finrank_eq_card_basis b

theorem bijective_linearCombination_of_freeTuple_edge_sphere :
    Function.Bijective (Fintype.linearCombination ℂ β) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_of_freeTuple_edge_sphere hp hsurj hc hβ
  have he : Fintype.linearCombination ℂ β = b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro f
    change (∑ i, f i • β i) = b.equivFun.symm f
    rw [Module.Basis.equivFun_symm_apply]
    simp only [hb]
  rw [he]
  exact b.equivFun.symm.bijective

end ComplexGeometry
