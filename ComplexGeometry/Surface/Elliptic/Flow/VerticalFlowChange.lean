module

public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow
import ComplexGeometry.Manifold.Flow.Period.ScaledTrajectory
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange

/-!
# Change of the period lattice under a change of the base frame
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
  {i j : κ}

variable [T2Space X] {b : B} {F G : ℂ → X → X}
  (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hG : IsEntireFiberFlow p (verticalField hp hs R U hU e j) (verticalFlowDomain hp R e j) G)
  (hi : b ∈ verticalFlowDomain hp R e i) (hj : b ∈ verticalFlowDomain hp R e j)

include hF hG hi hj

theorem vertical_flow_change {x : X} (hx : p x = b) (t : ℂ) :
    F t x = G (R.factor i j b * t) x := by
  refine hF.scale (D := ℂ) hG hi hj
    (fun _ hy ↦ hasFiberTimeCoordinate_vertical hp hs R U hU e (hy ▸ hi)) ?_ hx t
  intro y hy
  have hi' : p y ∈ R.domain i := hy ▸ hi.1
  have hj' : p y ∈ R.domain j := hy ▸ hj.1
  rw [verticalField_change hp hs R U hU e hi' hj',hy,smul_inv_smul₀ (R.factor_ne_zero hi.1 hj.1)]

theorem vertical_timePeriods_change (t : ℂ) :
    R.factor i j b * t ∈ timePeriods p G b ↔ t ∈ timePeriods p F b := by
  rw [hG.mem_timePeriods_iff_all hj,hF.mem_timePeriods_iff_all hi]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by
    rw [vertical_flow_change hp hs R U hU e hF hG hi hj hx t]

end ComplexGeometry
