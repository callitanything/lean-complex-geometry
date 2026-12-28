module

public import ComplexGeometry.Sheaf.Function.Structure
public import Oka.SteinSpace

/-!
# The manifold structure sheaf as a sheaf of continuous complex functions

The ring sheaf is the one defined by Mathlib. Evaluation is evaluation of
a smooth function over the complex numbers, on an arbitrary open set.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Oka
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M]

/-- The function data for applying analytic sheaf theorems to a complex manifold. -/
def holomorphicFunctions : Stein.Functions M where
  R := holomorphicStructureSheaf E M
  ev := fun {U} x ↦
    { toFun := fun g ↦ (show HolomorphicFunction E U from g) x
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  res := fun _ _ _ ↦ rfl
  ext := fun h ↦ ContMDiffMap.ext h
  cont := fun {U} g ↦ (show HolomorphicFunction E U from g).contMDiff.continuous

variable {E M}

theorem holomorphicFunctions_ev {U : Opens M} (g : HolomorphicFunction E U) (x : U) :
    (holomorphicFunctions E M).ev x g = g x := rfl

end ComplexGeometry
