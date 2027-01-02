module

import ComplexGeometry.Surface.Elliptic.Flow.VerticalPeriodPair
import ComplexGeometry.Curve.Uniformization.CurveLatticeSum
import ComplexGeometry.Analysis.Lattice.Sum.SeparatedLatticeSum
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlowChange

/-!
# Holomorphicity and boundedness of the vertical inverse power sums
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
  [T2Space X] {F : κ → ℂ → X → X}
  (hF : ∀ i, IsEntireFiberFlow p (verticalField hp hs R U hU e i)
    (verticalFlowDomain hp R e i) (F i))
  (hc : ∀ c, IsConnected (p ⁻¹' {c})) {k : ℕ} (hk : 2 < k)

include hF hk

include hc in
theorem contMDiffAt_vertical_latticeSum {i : κ} {b : B}
    (hb : b ∈ verticalFlowDomain hp R e i) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun c ↦ latticeSum (timePeriods p (F i) c) k) b := by
  obtain ⟨u,v,h⟩ := vertical_periodPair hp hs R U hU e (hF i) hc hb
  exact contMDiffAt_latticeSum hk h

theorem exists_vertical_latticeSum_bound {i : κ} {b : B} (hb : b ∈ R.domain i) :
    ∃ C : ℝ, ∀ᶠ c in 𝓝 b, c ∈ regularValueOpen e hp hp.continuous.isProperMap →
      ‖latticeSum (timePeriods p (F i) c) k‖ ≤ C := by
  obtain ⟨δ,hδ,ht⟩ := exists_timePeriods_bound hp hs R U hU e (hF i) hb
  obtain ⟨C,_,hC⟩ := exists_latticeSum_bound hδ hk
  refine ⟨C,?_⟩
  filter_upwards [ht,(R.domain i).isOpen.mem_nhds hb] with c h hci
  exact fun hc ↦ hC _ (h ⟨hci,hc⟩)

omit hk in
theorem vertical_latticeSum_change {i j : κ} {b : B}
    (hi : b ∈ verticalFlowDomain hp R e i) (hj : b ∈ verticalFlowDomain hp R e j) (n : ℕ) :
    latticeSum (timePeriods p (F j) b) n =
      (R.power (-(n : ℤ))).factor i j b * latticeSum (timePeriods p (F i) b) n := by
  rw [latticeSum_scale (R.factor_ne_zero hi.1 hj.1)
    (vertical_timePeriods_change hp hs R U hU e (hF i) (hF j) hi hj)]
  simp only [LineCocycle.power,zpow_neg,zpow_natCast]

end ComplexGeometry
