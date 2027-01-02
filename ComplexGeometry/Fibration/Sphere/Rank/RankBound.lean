module

import ComplexGeometry.Sheaf.Fiber.Rank.FirstRankBound
import ComplexGeometry.Fibration.Sphere.Rank.FirstRank
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Fibration.Sphere.Rank.FirstLocallyFree

/-!
# A single smooth fiber bounds the rank over the whole sphere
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

/-- The open supporting the tuple need not contain the regular value. -/
theorem card_le_finrank_regularFiber_sphere {V : Opens RiemannSphere}
    (hv : (V : Set RiemannSphere).Nonempty) {I : Type} [Fintype I]
    {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V} (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    Fintype.card I ≤ Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) := by
  obtain ⟨W, hw, J, hJ, t, ht⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype J := hJ
  have hcard := card_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc hv hs ⟨b, hw⟩ ht
  obtain ⟨c, hcb⟩ := exists_ne b
  obtain ⟨x, hx⟩ := hsurj c
  have hn : ∃ x, p x ≠ b := ⟨x, hx ▸ hcb⟩
  rw [hcard]
  exact card_le_finrank_regularFiber hp b e hd hn hp.continuous.isProperMap hw ht

theorem finrank_regularFiber_pos_sphere (hb : bettiNumber X 2 = 0) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    0 < Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) := by
  obtain ⟨W, hw, I, hI, s, hs⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype I := hI
  have hpos := card_pos_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc hb ⟨b, hw⟩ hs
  have hbound := card_le_finrank_regularFiber_sphere hp hsurj hc e b hd ⟨b, hw⟩ hs
  exact lt_of_lt_of_le hpos hbound

theorem nonempty_frameCover_holomorphicFirstDirectImage_sphere
    (hb : bettiNumber X 2 = 0)
    (hdim : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) ≤ 1) :
    Nonempty (HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) RiemannSphere) := by
  obtain ⟨W, hw, I, hI, s, hs⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype I := hI
  have hbound := card_le_finrank_regularFiber_sphere hp hsurj hc e b hd ⟨b, hw⟩ hs
  exact nonempty_frameCover_holomorphicFirstDirectImage_of_card_le hp hsurj hc hb ⟨b, hw⟩ hs
    (hbound.trans hdim)

end ComplexGeometry
