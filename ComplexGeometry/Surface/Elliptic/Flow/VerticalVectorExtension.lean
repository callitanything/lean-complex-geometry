module

public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
import ComplexGeometry.Surface.Fibration.VerticalField.DividedSurfaceVector
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberEquation
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveCorrection
import ComplexGeometry.LineBundle.Section.Power.PowerSectionCoeff
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Extension and zero set of the vertical field at arbitrary fibers
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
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
/-- The regular velocities in one source chart have a holomorphic extension.
Its value detects the differential of the primitive equation, including
at a nonreduced fiber. -/
theorem exists_verticalVector_extension {x : X} {i : κ} (hi : p x ∈ R.domain i) :
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      (W x ≠ 0 ↔ Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x)) ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (chartAt E x).source, U.val y ≠ 0 →
        W y = preferredToChart hy (verticalVector hp R U e i y) := by
  let b := p x
  let L := primitiveFiberLine hp hs b
  let v := L.coeff (primitiveFiberSection hp hs b).val (L.indexAt x)
  have hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x :=
    L.mem_sections_iff_at_index.mp (primitiveFiberSection hp hs b).property x
  have hvx : v x = 0 := (L.coeff_indexAt _ x).trans
    ((primitiveFiberSection_zero_iff hp hs b x).mpr rfl)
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
  refine ⟨dividedSurfaceVector e a v h n x,contMDiffAt_dividedSurfaceVector e ha hv hh h₀ n,
    dividedSurfaceVector_ne_zero_iff e ha₀ hvx h₀ n,?_⟩
  filter_upwards [(M.domain _).isOpen.mem_nhds hx,he,ht'.eventually_nhds,
    eventually_contMDiffAt_scalar ha,eventually_contMDiffAt_scalar hv] with y hyM hey hty hay hvy
  intro hy hu
  have hn : h y * v y ^ n ≠ 0 :=
    hey ▸ mt (M.coeff_eq_zero_iff U.val hyM).mp hu
  rw [preferredToChart_verticalVector hp R U e i hy (show p y ∈ (chartAt ℂ b).source from hyM.1.2),
    dividedSurfaceVector_eq e hy hay hvy n hty (right_ne_zero_of_mul hn),hey]

end ComplexGeometry
