module

import ComplexGeometry.Sheaf.DirectImage.Curve.CurveBaseEdge
import ComplexGeometry.Sheaf.Coefficient.Map.InjectiveCoefficientSections
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Growth of irregularity from a global section of the first direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.TopologicalComparison
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech.Comparison DirectImage

attribute [local instance] push_leftExact push_additive enough has_ext

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B]
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b}))

include hs hc in
/-- A nonzero section with real-valued coefficients over the entire base contributes to
irregularity even when it does not lift to cohomology with the same coefficients upstairs. -/
theorem curveGenus_lt_irregularity_of_coefficient_section
    {P : Type} [AddCommGroup P] (c : P →+ ℂ) (hi : Injective c) (hr : ∀ x, (c x).im = 0)
    (s : S (constantImage (⟨p,hp.continuous⟩ : C(X,B)) P 1).obj ⊤) (hn : s ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E X 1) := by
  have ht := hp.continuous.isProperMap
  have hz (b : B) : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    obtain ⟨a,ha⟩ := exists_ne b
    obtain ⟨x,rfl⟩ := hs a
    exact isAnalyticHypersurface_fiber hp ⟨x,ha⟩
  have hi' := injective_coefficientFirstToHolomorphic hp c ht hz hc hi hr
  have hv : coefficientFirstToHolomorphic hp c s ≠ 0 := by
    rw [← map_zero (coefficientFirstToHolomorphic hp c)]
    exact hi'.ne hn
  let := ((isCoherent_structureSheaf E X).higherDirectImage hp ht 1).finiteDimensional_cohomology 0
  let := nontrivial_of_ne _ _ hv
  rw [finrank_holomorphicCohomology_one_of_curve_map hp ht hs (fun b _ ↦ hc b)]
  exact Nat.lt_add_of_pos_right finrank_pos

include hs hc in
theorem curveGenus_lt_irregularity_of_integral_section
    (s : integralFirstSections (⟨p,hp.continuous⟩ : C(X,B)) ⊤) (hn : s ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E X 1) :=
  curveGenus_lt_irregularity_of_coefficient_section hp hs hc
    (Int.castRingHom ℂ).toAddMonoidHom Int.cast_injective (by simp) s hn

end ComplexGeometry
