module

public import ComplexGeometry.Sheaf.Module.RationalExtension.LocalPair

/-!
# The two holomorphic coefficients in a fixed frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {i j : ι} (h : V ≤ T.domain i) (a b : HolomorphicFunction E V)

def firstFunction (s : T.sections E V) : HolomorphicFunction E V :=
  ⟨T.first s.val i, fun p ↦ (s.property p).2 i (h p.property)⟩

def secondFunction (s : T.sections E V) : HolomorphicFunction E V :=
  ⟨fun p ↦ (s.val p).2, fun p ↦ (s.property p).1⟩

theorem firstFunction_inFrame : T.firstFunction h (T.inFrame h a b) = a :=
  ContMDiffMap.ext (T.first_inFrame h a b)

theorem secondFunction_inFrame : T.secondFunction (T.inFrame h a b) = b := rfl

theorem inFrame_first_second (s : T.sections E V) :
    T.inFrame h (T.firstFunction h s) (T.secondFunction s) = s := by
  apply Subtype.ext
  funext p
  apply Prod.ext
  · change T.first s.val i p + T.entry (T.indexAt p) i p * (s.val p).2 = (s.val p).1
    exact (T.first_change s.val (T.mem_domain p) (h p.property)).symm.trans (T.first_index s.val p)
  · rfl

theorem inFrame_eq_zero (he : T.inFrame h a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · rw [← T.firstFunction_inFrame h a b, he]
    apply ContMDiffMap.ext
    intro p
    change T.first (0 : V → ℂ × ℂ) i p = 0
    simp [first]
  · rw [← T.secondFunction_inFrame h a b, he]
    rfl

theorem inFrame_injective {a' b' : HolomorphicFunction E V}
    (he : T.inFrame h a b = T.inFrame h a' b') : a = a' ∧ b = b' := by
  constructor
  · exact (T.firstFunction_inFrame h a b).symm.trans
      ((congrArg (T.firstFunction h) he).trans (T.firstFunction_inFrame h a' b'))
  · exact congrArg T.secondFunction he

end ComplexGeometry.RationalExtension
