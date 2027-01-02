module

import ComplexGeometry.Sheaf.Module.Rank.FrameCoverRank
import ComplexGeometry.Fibration.Sphere.Rank.FirstLocallyFree
import ComplexGeometry.Fibration.Sphere.Period.IntegralImage
import ComplexGeometry.Sheaf.Fiber.Reduced.LocalReducedValue
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Module.Rank.ConnectedRank

/-!
# Rank of the first higher direct image over the sphere
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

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

variable {D : Opens RiemannSphere}
  {I : Type} [Fintype I]
  {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

theorem card_freeTuple_holomorphicFirstDirectImage_sphere
    (hD : (D : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s)
    {V : Opens RiemannSphere} {J : Type} [Fintype J]
    {t : J → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V}
    (hV : (V : Set RiemannSphere).Nonempty) (ht : HolomorphicModule.IsFreeTuple t) :
    Fintype.card I = Fintype.card J := by
  exact HolomorphicModule.IsFreeTuple.card_eq_of_preconnected
    (fun b ↦ exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b) hs ht hD hV

set_option backward.isDefEq.respectTransparency false in
theorem card_pos_freeTuple_holomorphicFirstDirectImage_sphere (hb : bettiNumber X 2 = 0)
    (hD : (D : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    0 < Fintype.card I := by
  obtain ⟨a, ha⟩ := hD
  obtain ⟨_, _, _, γ, _, _, _, _, hγ⟩ :=
    exists_integralFirstToHolomorphic_sphere hp hsurj hc hb a
  let t := HolomorphicModule.restrict (holomorphicFirstDirectImage hp) (show D ≤ ⊤ from le_top)
    (moduleCohomologyZero _ (integralFirstToHolomorphic hp γ))
  have hval : localReducedValue hp a ha t ≠ 0 := by
    dsimp [t]
    rw [localReducedValue_res, localReducedValue_top]
    exact (hγ a).2.1
  have ht : t ≠ 0 := by
    intro ht
    apply hval
    rw [ht, map_zero]
  exact hs.card_pos_of_ne_zero ht

theorem nonempty_frameCover_holomorphicFirstDirectImage_of_card_le (hb : bettiNumber X 2 = 0)
    (hD : (D : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s)
    (hr : Fintype.card I ≤ 1) :
    Nonempty (HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) RiemannSphere) := by
  have hpos := card_pos_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc hb hD hs
  have hone : Fintype.card I = 1 := by omega
  exact HolomorphicModule.IsFreeTuple.nonempty_frameCover_of_card_one
    (fun b ↦ exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b) hs hD hone

end ComplexGeometry
