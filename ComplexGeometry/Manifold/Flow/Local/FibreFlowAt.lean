module

public import ComplexGeometry.Manifold.Flow.Local.FibreTimeCoordinate
public import ComplexGeometry.Manifold.Flow.Local.TrajectoryUniqueness

/-!
# Holomorphic dependence on the initial point in a fibre
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}

/-- A flow at time `t` and initial value `x`. Holomorphic dependence
is joint in the complex time and the initial point. -/
structure IsFibreFlowAt (p : X → B) (V : X → E) (F : ℂ → X → X) (t : ℂ) (x : X) : Prop where
  initial : F 0 x = x
  projection : p (F t x) = p x
  holomorphic : ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞ (uncurry F) (t,x)
  trajectory : IsTrajectoryAt V (fun s ↦ F s x) t

theorem IsFibreFlowAt.congr (h : IsFibreFlowAt p V F t x)
    (h₀ : G 0 x = F 0 x) (he : uncurry G =ᶠ[𝓝 (t,x)] uncurry F) :
    IsFibreFlowAt p V G t x := by
  have het : G t x = F t x := he.eq_of_nhds
  have hc : Tendsto (fun s ↦ (s,x)) (𝓝 t) (𝓝 (t,x)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact ⟨h₀.trans h.initial,(congrArg p het).trans h.projection,
    h.holomorphic.congr_of_eventuallyEq he,h.trajectory.congr (hc.eventually he)⟩

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B]

/-- A fibre coordinate in which the given vector field has unit velocity. -/
def HasFibreTimeCoordinate (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [ChartedSpace D B] (p : X → B) (V : X → E) (x : X) : Prop :=
  ∃ φ : X → ℂ × D, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × D) ∞ φ x ∧
    (∀ y, (φ y).2 = chartAt D (p x) (p y)) ∧
    ∀ᶠ y in 𝓝 x, modelDifferential E (ℂ × D) φ y (V y) = (1,0)

theorem eqOn_trajectory_of_time_coordinates [T2Space X] {γ η : ℂ → X}
    {S : Set ℂ} (ho : IsOpen S) (hc : IsPreconnected S)
    (hγ : ∀ t ∈ S, IsTrajectoryAt V γ t) (hη : ∀ t ∈ S, IsTrajectoryAt V η t)
    (hv : ∀ t ∈ S, HasFibreTimeCoordinate D p V (γ t))
    (ht : t ∈ S) (he : γ t = η t) : EqOn γ η S := by
  refine eqOn_trajectory (F := ℂ × D) ho hc hγ hη ?_ ht he
  intro z hz
  obtain ⟨φ,hφ,_,h⟩ := hv z hz
  exact ⟨φ,(1,0),hφ,h⟩

end ComplexGeometry
