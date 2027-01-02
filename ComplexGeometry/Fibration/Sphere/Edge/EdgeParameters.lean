module

import ComplexGeometry.Fibration.Sphere.Edge.EdgeBasis
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Exponential.Injection
import ComplexGeometry.LineBundle.Exponential.Range

/-!
# Exponential coordinates for line bundles with trivial integral first Chern class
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
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {I : Type} [Fintype I] {β : I → holomorphicCohomology E X 1}
  (hβ : HolomorphicModule.IsFreeTuple
    (fun i ↦ moduleCohomologyZero _ (holomorphicFirstEdge hp (β i))))

include hβ

theorem chernClass_eq_zero_iff_of_freeTuple_edge_sphere (L : PicardGroup E X) :
    PicardGroup.chernClass L = 0 ↔
      ∃ c : I → ℂ, PicardGroup.exponentialClass (∑ i, c i • β i) = L := by
  classical
  rw [← PicardGroup.mem_range_exponentialClass_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, he⟩ := (bijective_linearCombination_of_freeTuple_edge_sphere hp hsurj hc hβ).2 x
    exact ⟨c, congrArg PicardGroup.exponentialClass (by simpa only [Fintype.linearCombination_apply] using he)⟩
  · rintro ⟨c, hc⟩
    exact ⟨∑ i, c i • β i, hc⟩

theorem chernClass_eq_zero_iff_existsUnique_of_freeTuple_edge_sphere
    (hb : bettiNumber X 1 = 0) (L : PicardGroup E X) :
    PicardGroup.chernClass L = 0 ↔
      ∃! c : I → ℂ, PicardGroup.exponentialClass (∑ i, c i • β i) = L := by
  classical
  rw [chernClass_eq_zero_iff_of_freeTuple_edge_sphere hp hsurj hc hβ]
  constructor
  · rintro ⟨c, he⟩
    refine ⟨c, he, ?_⟩
    intro d hd
    apply (bijective_linearCombination_of_freeTuple_edge_sphere hp hsurj hc hβ).1
    apply (PicardGroup.injective_exponentialClass_of_firstBetti_zero (E := E) hb)
    simpa only [Fintype.linearCombination_apply] using hd.trans he.symm
  · rintro ⟨c, hc, -⟩
    exact ⟨c, hc⟩

end ComplexGeometry
