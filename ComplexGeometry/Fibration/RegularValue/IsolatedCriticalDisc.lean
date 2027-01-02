module

import ComplexGeometry.Fibration.Plane.PlaneNeighborhood
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Small topological discs containing no further critical values
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)

include hp hpr in
omit [T2Space B] [T2Space M] in
theorem exists_disc_off_criticalValues (b : B) {U : Set B} (hu : U ∈ 𝓝 b) :
    ∃ V : Opens B, b ∈ V ∧ (V : Set B) ⊆ U ∧ Nonempty (↥V ≃ₜ ℂ) ∧
      ∀ x, p x ∈ V → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
  let S : Set B := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  have hS : IsClosed S ∧ IsDiscrete S := closed_discrete_criticalValues_curve hp hpr.isClosedMap
  have hc : IsClosed (S \ {b}) := isClosed_of_subset_discrete_closed sdiff_subset hS.2 hS.1
  have hnb : b ∈ (S \ {b})ᶜ := by simp
  have hn : U ∩ (S \ {b})ᶜ ∈ 𝓝 b := inter_mem hu (hc.isOpen_compl.mem_nhds hnb)
  obtain ⟨V, hb, hV, hplane⟩ := exists_plane_neighborhood hn
  refine ⟨V, hb, fun y hy ↦ (hV hy).1, hplane, ?_⟩
  intro x hx hxb
  by_contra hcrit
  exact (hV hx).2 ⟨⟨x, hcrit, rfl⟩, by simpa using hxb⟩

end ComplexGeometry
