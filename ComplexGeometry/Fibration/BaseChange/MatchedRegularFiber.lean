module
import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
import ComplexGeometry.Fibration.BaseChange.PowerGermFiber
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Surface.Elliptic.Period.LocalFiberPower

/-! # Unique lift points over fibers of multiplicity one -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hq hqclosed hf hmatch in
/-- Over a fiber of multiplicity one, the base and the lift value determine a unique germ. -/
theorem existsUnique_lift_point_of_multiplicity_one (x : X)
    (hm : fiberMultiplicity hp hs (p x) = 1) (i : ↥(q ⁻¹' {p x})) :
    ∃! y : HolomorphicLiftSpace E p q,
      holomorphicLiftBase E p q y = x ∧ holomorphicLiftValue E p q y = i.val := by
  obtain ⟨g,hg,hg0,_,hpow⟩ := primitiveFiber_local_power hp hs (p x) rfl
  obtain ⟨U,hx,_,A,H,hcoord⟩ := exists_powerData_of_local_power_at hp hs hq hqclosed hf hmatch x g hg hpow
  have hz : H.coordinate ⟨x,hx⟩ = 0 := (hcoord ⟨x,hx⟩).trans hg0
  exact H.existsUnique_lift_point ⟨x,hx⟩ hz hm i
end ComplexGeometry
