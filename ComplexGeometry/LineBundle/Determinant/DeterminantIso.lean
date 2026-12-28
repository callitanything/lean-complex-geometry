module

public import ComplexGeometry.LineBundle.Determinant.DeterminantSection
public import ComplexGeometry.LineBundle.Determinant.DeterminantTransition
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Independence of the determinant line from the chosen system of frames
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}

namespace TupleCover

variable (C : TupleCover N I ι) (D : TupleCover N I κ)
  {U V : Opens X} {i : ι} {j : κ} {x : X}

theorem detTransition_mem :
    C.detTransition D ∈ (C.detLine.homLine D.detLine).sections := by
  apply (C.detLine.mem_hom_iff_localFrame D.detLine).mpr
  intro i
  have he : (fun y : C.domain i ↦ C.detTransition D y.val *
      (C.detLine.localFrame (le_refl (C.domain i))).val y) =
      D.wedgeValue (C.frame i) ∘ (Subtype.val : C.domain i → X) := by
    funext y
    change C.detTransition D y.val * C.wedgeValue (C.frame i) y.val = _
    exact C.detTransition_mul_wedgeValue D (C.frame i) y.property
  change (fun y : C.domain i ↦ C.detTransition D y.val *
    (C.detLine.localFrame (le_refl (C.domain i))).val y) ∈ D.detLine.sectionsOn (C.domain i)
  rw [he]
  exact D.wedgeValue_mem_on (C.frame i)

/-- Changing all local frames preserves the determinant line. -/
def detLineIso : C.detLine.Iso D.detLine where
  hom := ⟨C.detTransition D, C.detTransition_mem D⟩
  ne_zero := C.detTransition_ne_zero D

theorem detLineIso_wedgeSection (v : I → onOpen N ⊤) :
    (C.detLineIso D).sectionsEquivComplex (C.wedgeSection v) = D.wedgeSection v := by
  apply Subtype.ext
  funext x
  change C.detTransition D x * C.wedgeValue v x = D.wedgeValue v x
  exact C.detTransition_mul_wedgeValue D v (by trivial)

end TupleCover

end HolomorphicModule

end ComplexGeometry
