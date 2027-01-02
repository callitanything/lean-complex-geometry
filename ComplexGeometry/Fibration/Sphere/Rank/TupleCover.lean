module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleCover
import ComplexGeometry.Fibration.Sphere.Rank.FirstLocallyFree
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
import ComplexGeometry.Sheaf.Module.Coordinates.TupleReindex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A system of frames of fixed size for the first direct image over the sphere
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

theorem nonempty_tupleCover_holomorphicFirstDirectImage_sphere {D : Opens RiemannSphere}
    {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}
    (hD : (D : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    Nonempty (HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) I RiemannSphere) := by
  exact HolomorphicModule.IsFreeTuple.nonempty_tupleCover
    (fun b ↦ exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b) hs hD

theorem exists_tupleCover_holomorphicFirstDirectImage_sphere :
    ∃ n : ℕ, Nonempty (HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) (Fin n) RiemannSphere) := by
  let b : RiemannSphere := Classical.choice inferInstance
  obtain ⟨D, hb, I, hI, s, hs⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype I := hI
  obtain ⟨t, ht⟩ := hs.exists_fin (n := Fintype.card I) rfl
  exact ⟨Fintype.card I, nonempty_tupleCover_holomorphicFirstDirectImage_sphere hp hsurj hc ⟨b, hb⟩ ht⟩

end ComplexGeometry
