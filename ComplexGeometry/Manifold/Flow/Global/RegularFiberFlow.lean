module

public import ComplexGeometry.Manifold.Flow.Global.Basic
import ComplexGeometry.Manifold.Flow.Local.FiberTimeCoordinate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flows of nonvanishing vertical fields on the regular locus
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B]
  [T2Space X] {U : Set B} {r : ℝ}
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]
  (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)

include e hp

omit [T2Space X] in
theorem hasFiberTimeCoordinate_of_regular (ho : IsOpen U)
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p x))
    (hv : ∀ x, p x ∈ U → IsHolomorphicVectorFieldAt V x)
    (ht : ∀ x, p x ∈ U → modelDifferential E D p x (V x) = 0)
    (hn : ∀ x, p x ∈ U → V x ≠ 0) (hx : p x ∈ U) :
    HasFiberTimeCoordinate D p V x := by
  have h := hp.continuous.continuousAt.eventually (ho.eventually_mem hx)
  exact exists_fiber_time_coordinate e hp (hd x hx) (h.mono hv) (hn x hx) (h.mono ht)

theorem exists_entire_flow_of_regular (hpr : IsProperMap p) (ho : IsOpen U)
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p x))
    (hv : ∀ x, p x ∈ U → IsHolomorphicVectorFieldAt V x)
    (ht : ∀ x, p x ∈ U → modelDifferential E D p x (V x) = 0)
    (hn : ∀ x, p x ∈ U → V x ≠ 0) :
    ∃ F, IsEntireFiberFlow p V U F :=
  exists_entire_fiber_flow
    (fun _ hx ↦ hasFiberTimeCoordinate_of_regular e hp ho hd hv ht hn hx) hpr ho

theorem eq_of_regular_trajectory {γ η : ℂ → X} (ho : IsOpen U)
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p x))
    (hv : ∀ x, p x ∈ U → IsHolomorphicVectorFieldAt V x)
    (ht : ∀ x, p x ∈ U → modelDifferential E D p x (V x) = 0)
    (hn : ∀ x, p x ∈ U → V x ≠ 0)
    (hγ : IsHolomorphicTrajectory V γ) (hη : IsHolomorphicTrajectory V η)
    (hm : ∀ t, p (γ t) ∈ U) (he : γ 0 = η 0) :
    γ = η := by
  apply funext
  intro t
  exact eqOn_trajectory_of_time_coordinates isOpen_univ isPreconnected_univ
    (fun z _ ↦ isHolomorphicTrajectory_iff_forall.mp hγ z)
    (fun z _ ↦ isHolomorphicTrajectory_iff_forall.mp hη z)
    (fun z _ ↦ hasFiberTimeCoordinate_of_regular e hp ho hd hv ht hn (hm z))
    (mem_univ 0) he (mem_univ t)

end ComplexGeometry
