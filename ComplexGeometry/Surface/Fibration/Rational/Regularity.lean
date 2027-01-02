module

import ComplexGeometry.Surface.Fibration.Rational.FiberDegree
import ComplexGeometry.Surface.Fibration.Rational.Support
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberDifferential
import ComplexGeometry.Surface.Elliptic.Equality.SmoothSupportPrimitive
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity

/-!
# Regularity at every fiber of negative canonical degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (d : finrank ℂ E = 2) (b : B)

include hc in
/-- Arithmetic genus zero excludes a common factor in the multiplicities.
Relative minimality excludes distinct components. -/
theorem regular_fiber_of_negative_degree (hm : IsRelativelyMinimal E p)
    (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0) :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
      arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
      fiberMultiplicity hp hs b = 1 ∧
      (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
      ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
      range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 := by
  obtain ⟨hk,hg⟩ := canonical_degree_of_negative_fiber hp hs hc d b hn
  have h₁ := fiberMultiplicity_one_of_arithmeticGenus_zero hp hs b d hg
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  obtain ⟨f,hf,he,hN⟩ := exists_rational_support_of_negative_fiber hp b (hc b) d D hm hn
  refine ⟨hk,hg,h₁,?_,f,hf,he,hN⟩
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hsmooth := hf.isSmoothHypersurface d
  rw [he] at hsmooth
  have hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b} :=
    Set.Subset.antisymm (fun _ hx ↦ hx.1)
      (fun x hx ↦ (hsmooth.slice x hx).mem_hypersurfaceRegularLocus e hx)
  exact (regularValue_iff_primitiveFiber hp hs b).mpr
    ⟨h₁,isDefiningSection_primitiveFiber_of_regularLocus hp hs b (hc b) hr e⟩

end ComplexGeometry
