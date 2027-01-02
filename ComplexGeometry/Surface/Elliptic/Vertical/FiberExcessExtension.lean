module

import ComplexGeometry.Surface.Elliptic.Vertical.ExcessCancellation
public import ComplexGeometry.Surface.Elliptic.Vertical.FiberExcess
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField
import ComplexGeometry.LineBundle.Section.Power.PowerSectionCoeff
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberEquation
import ComplexGeometry.Manifold.VectorField.GluingVelocity

/-!
# Local extension of the field divided by a fiber excess
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hU in
/-- The normalized vertical field has a second cancellation, by the
excess over the reduced support. The quotient is nonzero on that
support's regular locus. -/
theorem exists_fiberExcess_extension {x : X} {i : κ} (hi : p x ∈ R.domain i) :
    let A := fiberExcessLine hp hs (p x)
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      (x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x}) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, U.val y ≠ 0 →
        A.coeff (fiberExcessSection hp hs (p x)).val (A.indexAt x) y • W y =
          chartVelocity (verticalField hp hs R U hU e i) x y := by
  let b := p x
  let L := primitiveFiberLine hp hs b
  let v := L.coeff (primitiveFiberSection hp hs b).val (L.indexAt x)
  have hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x :=
    L.mem_sections_iff_at_index.mp (primitiveFiberSection hp hs b).property x
  let M := ((R.homLine (canonicalLine ℂ B)).pullback hp).homLine (canonicalLine E X)
  have hx : x ∈ M.domain ((i,b),x) :=
    ⟨⟨hi,mem_chart_source ℂ b⟩,mem_chart_source E x⟩
  obtain ⟨f,hf,hfx⟩ := hU b
  obtain ⟨h,hh,h₀,he⟩ := exists_unit_coeff_of_mapSections_powSection
    (primitiveFiberSection hp hs b) f (L.mem_domain x) hx (hfx _ rfl) hf
  obtain ⟨a,ha,ha₀,ht⟩ := exists_unit_primitiveFiberEquation hp hs (x := x) (b := b) rfl
  let n := fiberMultiplicity hp hs b - 1
  have ht' : curveParameter b ∘ p =ᶠ[𝓝 x] fun y ↦ a y * v y ^ (n+1) := by
    rw [show n+1 = fiberMultiplicity hp hs b from Nat.sub_add_cancel (fiberMultiplicity_pos hp hs b)]
    exact ht
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  let := D.finite.fintype
  obtain ⟨W,hw,hw₀,hwv⟩ := D.exists_excess_cancellation e ha ha₀ hh h₀ n
  refine ⟨W,hw,?_,?_⟩
  · rw [fiberDivisor_support] at hw₀
    exact hw₀
  filter_upwards [(M.domain _).isOpen.mem_nhds hx,he,ht'.eventually_nhds,hwv,
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    eventually_contMDiffAt_scalar ha,eventually_contMDiffAt_scalar hv] with
    y hyM hey hty hyw hy hay hvy
  intro hu
  rw [hyw,chartVelocity,verticalField_eq hp hs R U hU e
    (show p y ∈ R.domain i from hyM.1.1) hu]
  change dividedSurfaceVector e a v h n x y =
    preferredToChart hy (verticalVector hp R U e i y)
  have hn : h y * v y ^ n ≠ 0 :=
    hey ▸ mt (M.coeff_eq_zero_iff U.val hyM).mp hu
  rw [preferredToChart_verticalVector hp R U e i hy (show p y ∈ (chartAt ℂ b).source from hyM.1.2),
    dividedSurfaceVector_eq e hy hay hvy n hty (right_ne_zero_of_mul hn),hey]

end ComplexGeometry
