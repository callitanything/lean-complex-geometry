module

import ComplexGeometry.Fibration.Sphere.Rank.RankBound
import ComplexGeometry.Fibration.Sphere.Rank.RankLower
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The rank equals the irregularity at a fiber of maximal first Betti number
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

variable (h : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1)

include h

theorem card_eq_finrank_regularFiber_sphere
    (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    Fintype.card I = Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  have hupper := card_le_finrank_regularFiber_sphere hp hsurj hc e b hd hv hs
  have hlower := firstBetti_le_twice_card_regularFiber_sphere hp hsurj hc e b hd hv hs
  have htwice : 2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) ≤
      2 * Fintype.card I := by
    exact_mod_cast h.trans hlower
  exact le_antisymm hupper (by omega)

theorem twice_card_eq_firstBetti_regularFiber_sphere
    (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    (↑(2 * Fintype.card I) : ℕ∞) = bettiNumber ↥(p ⁻¹' {b}) 1 := by
  apply le_antisymm
  · have hcard := card_eq_finrank_regularFiber_sphere hp hsurj hc e b hd h hv hs
    rw [hcard]
    exact h
  · exact firstBetti_le_twice_card_regularFiber_sphere hp hsurj hc e b hd hv hs

end ComplexGeometry
