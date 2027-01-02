module

import ComplexGeometry.Sheaf.Module.RationalExtension.PairFormulas
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Module.RationalExtension.LocalPair
public import ComplexGeometry.Sheaf.Module.RationalExtension.Sheaf

/-!
# Expansion in a local frame of the triangular extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite HolomorphicModule

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable (E) in
/-- The two coordinate vectors of frame `i`. -/
def frame (i : ι) : Fin 2 → onOpen (T.moduleSheaf E) (T.domain i) :=
  ![T.inFrame (E := E) (le_refl (T.domain i)) 1 0,
    T.inFrame (E := E) (le_refl (T.domain i)) 0 1]

theorem frame_sum {i : ι} (h : V ≤ T.domain i) (f : Fin 2 → HolomorphicFunction E V) :
    (∑ j, f j • restrict (T.moduleSheaf E) h (T.frame E i j)) =
      T.inFrame h (f 0) (f 1) := by
  rw [Fin.sum_univ_two]
  change (f 0 • T.inFrame h 1 0 + f 1 • T.inFrame h 0 1 : T.sections E V) = _
  apply Subtype.ext
  funext p
  change f 0 p • T.inFrameValue i (1 : HolomorphicFunction E V) 0 p +
      f 1 p • T.inFrameValue i (0 : HolomorphicFunction E V) 1 p = T.inFrameValue i (f 0) (f 1) p
  apply Prod.ext <;> simp [inFrameValue]
  ring

theorem exists_frame_expansion {i : ι} (h : V ≤ T.domain i)
    (s : onOpen (T.moduleSheaf E) V) :
    ∃ f : Fin 2 → HolomorphicFunction E V,
      (∑ j, f j • restrict (T.moduleSheaf E) h (T.frame E i j)) = s := by
  refine ⟨![T.firstFunction (E := E) h s, T.secondFunction (E := E) (V := V) s], ?_⟩
  rw [T.frame_sum]
  exact T.inFrame_first_second (E := E) h s

end ComplexGeometry.RationalExtension
