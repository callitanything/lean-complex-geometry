module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Fibration.Sphere.Rank.ReducedDetection
import ComplexGeometry.Fibration.Sphere.Period.ConstantSphereValue
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveCoefficientSection
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Curve.Topology.CurveHomology
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular

/-!
# A nonzero locally integral class is nonzero on every reduced fiber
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

theorem LocallyFromCoefficients.existsUnique_integralSection_sphere
    {x : holomorphicCohomology E X 1} (hx : x ≠ 0)
    (h : LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (Int.castRingHom ℂ).toAddMonoidHom x) :
    ∃! γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤, ∀ b : RiemannSphere,
      let v := integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap
        b (U := ⊤) trivial γ
      v ≠ 0 ∧ holomorphicRestriction E (p ⁻¹' {b}) 1 x ≠ 0 ∧
        holomorphicRestriction E (p ⁻¹' {b}) 1 x =
          Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1 v := by
  let q : C(X, RiemannSphere) := ⟨p, hp.continuous⟩
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  have hi : Injective (Int.castRingHom ℂ).toAddMonoidHom := by
    intro a b hab
    change (a : ℂ) = (b : ℂ) at hab
    exact_mod_cast hab
  have hr (n : ℤ) : ((Int.castRingHom ℂ).toAddMonoidHom n).im = 0 := by simp
  obtain ⟨γ, hγ, hu⟩ := h.existsUnique_section_curve hp hsurj hc J hi hr
  obtain ⟨b, hb, hbx⟩ := exists_regular_holomorphicRestriction_ne_zero hp hsurj hc hx
  have hbγ : constantValue q J hp.continuous.isProperMap b (U := ⊤) trivial γ ≠ 0 := by
    intro hz
    apply hbx
    rw [hγ b, hz, map_zero]
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  have hval (a : RiemannSphere) : constantValue q J hp.continuous.isProperMap a (U := ⊤) trivial γ ≠ 0 :=
    constantValue_ne_zero_of_regular_sphere hp hsurj J γ ⟨b, hb, hbγ⟩ a
  refine ⟨γ, ?_, ?_⟩
  · intro a
    refine ⟨hval a, ?_, hγ a⟩
    intro hz
    have hne : ∃ x, p x ≠ a := by
      obtain ⟨c, hc⟩ := exists_ne a
      obtain ⟨y, hy⟩ := hsurj c
      exact ⟨y, hy ▸ hc⟩
    have hZ := isAnalyticHypersurface_fiber hp hne
    let : CompactSpace ↥(p ⁻¹' {a}) := isCompact_iff_compactSpace.mp
      (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
    let : ConnectedSpace ↥(p ⁻¹' {a}) := isConnected_iff_connectedSpace.mp
      (isConnected_fiber_curve hp hsurj hc hp.continuous.isProperMap a)
    apply hval a
    apply (hZ.injective_H_one (Int.castRingHom ℂ).toAddMonoidHom hi hr)
    simpa only [map_zero] using (hγ a).symm.trans hz
  · intro δ hδ
    apply hu δ
    intro a
    exact (hδ a).2.2

end ComplexGeometry
