module

public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Sheaf.Module.RationalExtension.Sections

/-!
# Passing between a local frame and the stored values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {i j : ι} (h : V ≤ T.domain i) (a b : HolomorphicFunction E V)

def inFrameValue (i : ι) (a b : HolomorphicFunction E V) (p : V) : ℂ × ℂ :=
  (a p + T.entry (T.indexAt p) i p * b p, b p)

include h in
theorem first_inFrameValue {p : V} (hj : p.val ∈ T.domain j) :
    T.first (T.inFrameValue i a b) j p = a p + T.entry j i p * b p := by
  rw [first, ← T.entry_add hj (T.mem_domain p) (h p.property)]
  simp only [inFrameValue]
  ring

/-- The section with given first and second coefficients in the specified frame. -/
def inFrame : T.sections E V :=
  ⟨T.inFrameValue i a b, by
    intro p
    refine ⟨b.contMDiff p,fun j hj ↦ ?_⟩
    have h₁ := (T.contMDiffAt_entry (E := E) hj (h p.property)).comp p
      (contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (n := ∞) (U := V) p)
    apply ((a.contMDiff p).add (h₁.mul (b.contMDiff p))).congr_of_eventuallyEq
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((T.domain j).isOpen.mem_nhds hj)] with q hq
    exact T.first_inFrameValue h a b hq⟩

theorem first_inFrame (p : V) : T.first (T.inFrame h a b).val i p = a p := by
  change T.first (T.inFrameValue i a b) i p = a p
  rw [T.first_inFrameValue h a b (h p.property), T.entry_self (h p.property), zero_mul, add_zero]

theorem second_inFrame (p : V) : ((T.inFrame h a b).val p).2 = b p := rfl

end ComplexGeometry.RationalExtension
