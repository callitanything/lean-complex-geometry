module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeInvariants

/-!
# Monotonicity of monodromy invariants on shrinking the base
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X,B)) {U W : Opens B}

theorem invariantFibreClasses_mono (h : U ≤ W) (a : U) (n : ℕ) :
    invariantFibreClasses p (⟨a.val,h a.property⟩ : W) n ≤ invariantFibreClasses p a n := by
  intro α hα
  rw [mem_invariantFibreClasses_iff] at hα ⊢
  let j : U → W := fun x ↦ ⟨x.val,h x.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk fun x ↦ h x.property
  intro γ T
  exact hα (γ.map hj) T

theorem invariantFibreClasses_top_of_le (h : U ≤ W) (a : U) (n : ℕ)
    (hW : invariantFibreClasses p (⟨a.val,h a.property⟩ : W) n = ⊤) :
    invariantFibreClasses p a n = ⊤ :=
  top_unique (hW ▸ invariantFibreClasses_mono p h a n)

end ComplexGeometry
