module

import ComplexGeometry.Fibration.Sphere.Period.IntegralSection
import ComplexGeometry.LineBundle.Log.Period.IntegralPointLift
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A nowhere vanishing integral section on the Riemann sphere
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

/-- A multiple of the pullback of any point has an exponential lift whose
integral classes and holomorphic restrictions on all reduced fibers are
simultaneously nonzero. The first Betti number is unrestricted. -/
theorem exists_integralSection_sphere (hb : bettiNumber X 2 = 0) (a : RiemannSphere) :
    ∃ (n : ℕ) (_ : 0 < n) (x : holomorphicCohomology E X 1)
      (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤),
      x ≠ 0 ∧ PicardGroup.exponentialClass x =
        PicardGroup.pullback hp ((CurveDivisor.line (CurveDivisor.point a)).picardClass ^ n) ∧
      LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (Int.castRingHom ℂ).toAddMonoidHom x ∧
      ∀ b : RiemannSphere,
        let v := integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap
          b (U := ⊤) trivial γ
        v ≠ 0 ∧ holomorphicRestriction E (p ⁻¹' {b}) 1 x ≠ 0 ∧
          holomorphicRestriction E (p ⁻¹' {b}) 1 x =
            Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1 v := by
  obtain ⟨n, hn, x, hx, he, hl⟩ := exists_nonzero_locallyIntegral_of_point hp hsurj hb a
  obtain ⟨γ, hγ, _⟩ := hl.existsUnique_integralSection_sphere hp hsurj hc hx
  exact ⟨n, hn, x, γ, hx, he, hl, hγ⟩

end ComplexGeometry
