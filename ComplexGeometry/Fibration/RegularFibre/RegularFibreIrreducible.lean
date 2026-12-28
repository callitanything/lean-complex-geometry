module

public import ComplexGeometry.AnalyticSet.Regular.RegularCriterion
public import ComplexGeometry.Fibration.RegularValue.RegularFibreLocus
public import ComplexGeometry.Fibration.RegularFibre.FibreHypersurface

/-!
# A connected regular fibre over a curve is irreducible
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [PreconnectedSpace X] [T1Space B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hs : Surjective p)

include hp hd hs

theorem isIrreducibleAnalyticSubset_of_regularFibre (hc : IsConnected (p ⁻¹' {b})) :
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  obtain ⟨c, hcb⟩ := exists_ne b
  obtain ⟨x, hx⟩ := hs c
  have hn : ∃ x, p x ≠ b := ⟨x, hx ▸ hcb⟩
  have hZ := isAnalyticHypersurface_fibre hp hn
  apply hZ.irreducible_iff_connected_regularLocus.mpr
  rw [hypersurfaceRegularLocus_regularFibre hp hd]
  exact hc

end ComplexGeometry
