module

import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermSurjection
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Fibration.Sphere.Rank.FirstLocallyFree

/-!
# Lifting a class on a regular fiber to a neighborhood in the base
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

include h in
omit [ConnectedSpace X] hsurj in
theorem surjective_holomorphicFirstGerm_regularFiber_sphere
    (hb : b ∈ V) (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    Surjective ((holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb) := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b hd)
  exact surjective_holomorphicFirstGerm hp b hb A.contMDiff_val hs hp.continuous.isProperMap h

include h in
theorem exists_holomorphicFirstGerm_regularFiber_sphere :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    ∃ (D : Opens RiemannSphere) (hD : b ∈ D),
      Surjective ((holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hD) := by
  obtain ⟨D, hD, J, hJ, t, ht⟩ := exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b
  let : Fintype J := hJ
  exact ⟨D, hD, surjective_holomorphicFirstGerm_regularFiber_sphere hp hc e b hd h hD ht⟩

end ComplexGeometry
