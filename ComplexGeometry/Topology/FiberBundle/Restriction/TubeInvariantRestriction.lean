module

public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants

/-!
# Monotonicity of monodromy invariants on shrinking the base
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X,B)) {U W : Opens B}

theorem invariantFiberClasses_mono (h : U ≤ W) (a : U) (n : ℕ) :
    invariantFiberClasses p (⟨a.val,h a.property⟩ : W) n ≤ invariantFiberClasses p a n := by
  intro α hα
  rw [mem_invariantFiberClasses_iff] at hα ⊢
  let j : U → W := fun x ↦ ⟨x.val,h x.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk fun x ↦ h x.property
  intro γ T
  exact hα (γ.map hj) T

theorem invariantFiberClasses_top_of_le (h : U ≤ W) (a : U) (n : ℕ)
    (hW : invariantFiberClasses p (⟨a.val,h a.property⟩ : W) n = ⊤) :
    invariantFiberClasses p a n = ⊤ :=
  top_unique (hW ▸ invariantFiberClasses_mono p h a n)

end ComplexGeometry
