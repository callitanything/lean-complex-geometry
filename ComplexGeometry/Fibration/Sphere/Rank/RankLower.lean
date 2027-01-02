module

import ComplexGeometry.Sheaf.Fiber.Rank.FiberRankLower
import ComplexGeometry.Fibration.Sphere.Rank.FirstRank
import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Fibration.Sphere.Rank.FirstLocallyFree

/-!
# A smooth fiber gives a lower bound on the rank over the whole sphere
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable {V : Opens RiemannSphere}
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V}

include e hd in
theorem firstBetti_le_twice_card_regularFiber_sphere
    (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    bettiNumber ↥(p ⁻¹' {b}) 1 ≤ (↑(2 * Fintype.card I) : ℕ∞) := by
  obtain ⟨W, hw, J, hJ, t, ht⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype J := hJ
  have hcard := card_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc hv hs ⟨b, hw⟩ ht
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b hd)
  rw [hcard]
  exact firstBetti_le_twice_card_of_fiber hp b hw A.contMDiff_val ht hp.continuous.isProperMap

end ComplexGeometry
