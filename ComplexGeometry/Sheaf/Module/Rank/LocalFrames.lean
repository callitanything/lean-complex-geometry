module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Local frames of a fixed finite rank

The index set of each basis is `Fin r`. In particular the condition makes
sense for rank zero and requires no choice of coordinates on the base.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Every point has a neighbourhood with a basis of `r` local sections. -/
def HasLocalFrames (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ s : Fin r → onOpen N U, IsFreeTuple s

variable {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

/-- Forget the common rank in the local criterion for a finite free module. -/
theorem HasLocalFrames.freeTuples (h : HasLocalFrames N r) (x : X) :
    ∃ U : Opens X, x ∈ U ∧
      ∃ (I : Type) (_ : Fintype I) (s : I → onOpen N U), IsFreeTuple s := by
  obtain ⟨U, hx, s, hs⟩ := h x
  exact ⟨U, hx, Fin r, inferInstance, s, hs⟩

end ComplexGeometry.HolomorphicModule
