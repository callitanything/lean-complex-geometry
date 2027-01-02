module

public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Algebra.Character.InvariantCharacters
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

/-!
# The first Betti number computed on a finite cover
-/

public section

open Function

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] {p : X → Y} {x : X} {y : Y}

/-- Compute the first Betti number using characters upstairs which agree
on elements conjugate downstairs, for any finite connected covering. -/
theorem firstBettiNumber_eq_invariantCharacters (hp : IsCoveringMap p)
    (hs : Surjective p) (he : p x = y) (hf : Finite {a : X // p a = y}) :
    firstBettiNumber Y = Cardinal.toENat (Module.rank ℝ
      (invariantCharacters (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he))) := by
  have := hs.pathConnectedSpace hp.continuous
  have : Nonempty {a : X // p a = y} := ⟨⟨x, he⟩⟩
  have hi := Subgroup.finiteIndex_iff.mpr ((index_fundamentalGroup_map hp he).trans_ne
    Nat.card_pos.ne')
  let e := invariantCharactersEquiv _ (injective_fundamentalGroup_map hp he) hi
  rw [firstBettiNumber_eq_rank_characters y]
  simpa only [Cardinal.toENat_lift] using congrArg Cardinal.toENat e.lift_rank_eq

end ComplexGeometry
