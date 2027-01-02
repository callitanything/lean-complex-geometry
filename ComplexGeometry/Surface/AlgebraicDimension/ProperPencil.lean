module

import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Divisor.Component.RegularComponentPoints
public import Mathlib.Algebra.Module.Submodule.Union
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor

/-!
# Choosing a pencil with finite base locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {s t : L.sections}

/-- Avoid every component of the fixed divisor with a single complementary section.
The finite exceptional set may meet every component. -/
theorem IsCompactDivisor.exists_finite_commonZeros_of_generated
    {κ : Type*} {K : LineCocycle E M κ}
    (D : IsCompactDivisor s) (d : finrank ℂ E = 2) {Z : Set M} (hZ : Z.Finite)
    (h : ∀ x ∉ Z, ∃ v : K.sections, v.val x ≠ 0) :
    ∃ t : K.sections, (commonZeros s t).Finite := by
  classical
  let := D.finite.fintype
  have hp (C : ↥(divisorComponents s)) : ∃ x ∈ C.val, x ∉ Z := by
    have hi := D.hypersurface.infinite_regular_component C.property d
    obtain ⟨x, hx, hz⟩ := not_subset.mp (fun hs ↦ hi (hZ.subset hs))
    exact ⟨x, hx.1, hz⟩
  choose p hp hz using hp
  let f (C : ↥(divisorComponents s)) : Module.Dual ℂ K.sections :=
    { toFun := fun v ↦ v.val (p C)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨t, ht⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f
    (fun C ↦ h (p C) (hz C))
  exact ⟨t, (D.finite_commonZeros_iff d).mpr fun C ↦ ⟨p C, hp C, ht C⟩⟩

end ComplexGeometry.LineCocycle
