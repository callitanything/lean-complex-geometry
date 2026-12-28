module

public import ComplexGeometry.AnalyticSet.Complement.ComplementFinite
public import ComplexGeometry.Fibration.Connected.FibreTrace

/-!
# Finite generation after restoring a discrete set of fibres
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {V : Opens B}

omit [T2Space B] in
theorem moduleFinite_firstHomology_of_tube
    (hd : IsDiscrete (V : Set B)ᶜ) (hn : (fibreTube hp.continuous V : Set M).Nonempty)
    [Module.Finite ℤ (FirstHomology (fibreTube hp.continuous V))] :
    Module.Finite ℤ (FirstHomology M) := by
  exact (isAnalyticComplement_fibreTube hp hd).moduleFinite_firstHomology hn

end ComplexGeometry
