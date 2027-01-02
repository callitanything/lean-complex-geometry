module

import ComplexGeometry.AnalyticSet.Regular.RegularCriterion
import ComplexGeometry.Fibration.RegularValue.RegularFiberLocus
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# A connected regular fiber over a curve is irreducible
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

theorem isIrreducibleAnalyticSubset_of_regularFiber (hc : IsConnected (p ⁻¹' {b})) :
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  obtain ⟨c, hcb⟩ := exists_ne b
  obtain ⟨x, hx⟩ := hs c
  have hn : ∃ x, p x ≠ b := ⟨x, hx ▸ hcb⟩
  have hZ := isAnalyticHypersurface_fiber hp hn
  apply hZ.irreducible_iff_connected_regularLocus.mpr
  rw [hypersurfaceRegularLocus_regularFiber hp hd]
  exact hc

end ComplexGeometry
