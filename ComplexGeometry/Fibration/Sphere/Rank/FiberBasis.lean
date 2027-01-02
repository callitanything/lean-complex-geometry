module

public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermSurjection
import ComplexGeometry.Sheaf.Fiber.Rank.FirstRankBound

/-!
# Base change in degree one at fibers of maximal first Betti number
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

variable (hb : b ∈ V) (hs : HolomorphicModule.IsFreeTuple s)

include hs hb

theorem existsUnique_fiberCoordinates_sphere
    (h : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    ∀ t : holomorphicCohomology F ↥(p ⁻¹' {b}) 1, ∃! c : I → ℂ,
      (∑ i, c i • (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb (s i)) = t := by
  classical
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b hd)
  have hn : ∃ x, p x ≠ b := by
    obtain ⟨c, hc⟩ := exists_ne b
    obtain ⟨x, hx⟩ := hsurj c
    exact ⟨x, hx ▸ hc⟩
  let q (i : I) := (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb (s i)
  have hl : LinearIndependent ℂ q :=
    linearIndependent_regularFiberValue hp b e hd hn hp.continuous.isProperMap hb hs
  have hspan : Submodule.span ℂ (Set.range q) = ⊤ :=
    span_holomorphicFirstGerm_eq_top hp b hb A.contMDiff_val hs hp.continuous.isProperMap h
  change ∀ t : holomorphicCohomology F ↥(p ⁻¹' {b}) 1, ∃! c : I → ℂ, (∑ i, c i • q i) = t
  intro t
  have ht : t ∈ Submodule.span ℂ (Set.range q) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
  refine ⟨c, hc, ?_⟩
  intro d hd'
  funext i
  have hz : (∑ j, (d j - c j) • q j) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hd', hc, sub_self]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hl) _ hz i)

end ComplexGeometry
