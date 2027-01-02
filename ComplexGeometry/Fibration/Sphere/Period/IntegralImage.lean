module

import ComplexGeometry.Fibration.Sphere.Period.IntegralComparison
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicReducedValue
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Fibration.Sphere.Period.IntegralLift

/-!
# A global integral section whose holomorphic image is detected on every reduced fiber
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

/-- An exponential lift of a positive multiple of a prescribed point
gives a section of the first higher direct image of the integers.
Its image by the coefficient morphism agrees with the edge section
of the lift and restricts nontrivially even on singular reduced fibers. -/
theorem exists_integralFirstToHolomorphic_sphere (hb : bettiNumber X 2 = 0) (a : RiemannSphere) :
    ∃ (n : ℕ) (_ : 0 < n) (x : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      x ≠ 0 ∧ PicardGroup.exponentialClass x =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point a)).picardClass ^ n) ∧
      LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (Int.castRingHom ℂ).toAddMonoidHom x ∧
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp x ∧
      ∀ b : RiemannSphere,
        let v := integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap
          b (U := ⊤) trivial γ
        v ≠ 0 ∧ holomorphicFirstReducedValue hp b (integralFirstToHolomorphic hp γ) ≠ 0 ∧
          holomorphicFirstReducedValue hp b (integralFirstToHolomorphic hp γ) =
            holomorphicRestriction E (p ⁻¹' {b}) 1 x ∧
          holomorphicRestriction E (p ⁻¹' {b}) 1 x =
            Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1 v := by
  obtain ⟨n, hn, x, γ, hx, he, hl, hv⟩ := exists_integralSection_sphere hp hsurj hc hb a
  have hγ : integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp x :=
    integralFirstToHolomorphic_eq_edge_sphere hp hsurj hc γ x (fun b _ ↦ (hv b).2.2)
  refine ⟨n, hn, x, γ, hx, he, hl, hγ, ?_⟩
  intro b
  have heval : holomorphicFirstReducedValue hp b (integralFirstToHolomorphic hp γ) =
      holomorphicRestriction E (p ⁻¹' {b}) 1 x := by
    rw [hγ, holomorphicFirstReducedValue_edge]
  exact ⟨(hv b).1, heval ▸ (hv b).2.1, heval, (hv b).2.2⟩

end ComplexGeometry
