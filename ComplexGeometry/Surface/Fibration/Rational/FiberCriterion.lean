module

import ComplexGeometry.Surface.Fibration.Rational.PencilFactor
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.Adjoint.CurveAlternative

/-!
# Rational fibers from the failure of the canonical curve test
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
variable {d : finrank ℂ E = 2} (hm : IsMinimalSurface E M)

include hm

theorem rational_fibers_of_free_negative_pencil
    {ι : Type*} {L : LineCocycle E M ι} {s t : L.sections} (h : commonZeros s t = ∅)
    (ht : t ≠ 0) (hi : ∀ c : ℂ, s ≠ c • t)
    (hn : (canonicalLine E M).intersectionNumber d L < 0) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 := by
  obtain ⟨B,t₁,t₂,t₃,hT,hB,hC,hN,p,_,_,_,_,_,_,_,hp,hs,hh⟩ :=
    exists_rational_factor_of_negative_pencil s t h d hm hn ht hi
  exact ⟨B,t₁,t₂,t₃,hT,hB,hC,hN,p,hp,hs,hh⟩

theorem rational_fibers_or_proportional_curve_or_excess
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases negative_pencil_or_proportional_curve_or_excess hm hn with
    ⟨_,_,_,h,ht,hi,_,hk⟩ | he
  · exact Or.inl (rational_fibers_of_free_negative_pencil hm h ht hi hk)
  exact Or.inr he

end ComplexGeometry
