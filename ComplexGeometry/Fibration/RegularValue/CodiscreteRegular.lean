module

import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import Mathlib.Topology.DiscreteSubset
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Regular values near any point of a curve

The codiscrete filter tests a property on a punctured neighborhood
of every point. Closedness of the map suffices here.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

include hp in
theorem eventually_regularValue_curve (hc : IsClosedMap p) :
    ∀ᶠ b in Filter.codiscrete B, ∀ x, p x = b →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  have hcritical : (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)})ᶜ ∈
      Filter.codiscrete B :=
    compl_mem_codiscrete_iff.mpr (closed_discrete_criticalValues_curve hp hc)
  filter_upwards [hcritical] with b hb x hx
  by_contra hn
  exact hb ⟨x, hn, hx⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)

theorem regularValueOpen_mem_codiscrete (hpr : IsProperMap p) :
    (regularValueOpen e hp hpr : Set B) ∈ Filter.codiscrete B := by
  filter_upwards [eventually_regularValue_curve hp hpr.isClosedMap] with b hb
  exact (mem_regularValueOpen e hp hpr b).mpr hb

end ComplexGeometry
