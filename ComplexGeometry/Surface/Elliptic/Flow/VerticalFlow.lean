module

public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
import ComplexGeometry.Surface.Elliptic.Flow.VerticalPeriodBound
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Flow.Global.RegularFiberFlow
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange

/-!
# The entire flow of the corrected vertical field on regular fibers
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
  [T2Space X]

/-- The open set on which the selected frame and the regular fibers
are both available. -/
def verticalFlowDomain (i : κ) : Opens B :=
  R.domain i ⊓ regularValueOpen e hp hp.continuous.isProperMap

variable {i : κ}

omit [T2Space X] in
theorem hasFiberTimeCoordinate_vertical {x : X} (hx : p x ∈ verticalFlowDomain hp R e i) :
    HasFiberTimeCoordinate ℂ p (verticalField hp hs R U hU e i) x := by
  refine hasFiberTimeCoordinate_of_regular e hp (verticalFlowDomain hp R e i).isOpen ?_ ?_ ?_ ?_ hx
  · exact fun y hy ↦ ((mem_regularValueOpen e hp _ _).mp hy.2) y rfl
  · exact fun _ hy ↦ holomorphic_verticalField hp hs R U hU e hy.1
  · exact fun _ hy ↦ modelDifferential_verticalField hp hs R U hU e hy.1
  · exact fun _ hy ↦ verticalField_ne_zero_of_regular hp hs R U hU e hy.1
      ((mem_regularValueOpen e hp _ _).mp hy.2)

theorem exists_vertical_flow (i : κ) :
    ∃ F, IsEntireFiberFlow p (verticalField hp hs R U hU e i)
      (verticalFlowDomain hp R e i) F :=
  exists_entire_fiber_flow
    (fun _ hx ↦ hasFiberTimeCoordinate_vertical hp hs R U hU e hx)
    hp.continuous.isProperMap (verticalFlowDomain hp R e i).isOpen

omit [T2Space X] in
theorem vertical_flow_lattice {F : ℂ → X → X}
    (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i)
      (verticalFlowDomain hp R e i) F) {b : B}
    (hb : b ∈ verticalFlowDomain hp R e i) (hc : IsPreconnected (p ⁻¹' {b})) :
    ∃ _ : DiscreteTopology (timePeriods p F b), IsZLattice ℝ (timePeriods p F b) := by
  have hd := (mem_regularValueOpen e hp hp.continuous.isProperMap b).mp hb.2
  obtain ⟨x,hx⟩ := hs b
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
  refine hF.timePeriods_lattice hb (regularFiberAtlas e hp b hd) ?_ hc hx
  exact fun y hy ↦ verticalField_ne_zero_of_regular hp hs R U hU e (hy ▸ hb.1)
    (fun z hz ↦ hd z (hz.trans hy))

theorem exists_timePeriods_bound {F : ℂ → X → X}
    (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i)
      (verticalFlowDomain hp R e i) F) {b : B} (hb : b ∈ R.domain i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b, c ∈ verticalFlowDomain hp R e i →
      ∀ t ∈ timePeriods p F c, t ≠ 0 → δ ≤ ‖t‖ := by
  obtain ⟨δ,hδ,ht⟩ := exists_vertical_period_bound hp hs R U hU e hb
  refine ⟨δ,hδ,ht.mono ?_⟩
  intro c h hc t hmem hne
  obtain ⟨x,hx⟩ := hs c
  have hx' : p x ∈ verticalFlowDomain hp R e i := hx ▸ hc
  exact h ((mem_regularValueOpen e hp _ _).mp hc.2) _ (hF.trajectory hx')
    ((hF.projection hx' _).trans hx) t hne
    (((hF.mem_timePeriods_iff_all hc).mp hmem x hx).trans (hF.initial hx').symm)

end ComplexGeometry
