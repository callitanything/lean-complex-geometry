module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import Oka.LocalGeneration
public import Oka.SolvedRelations

/-!
# Minimal systems of generators of holomorphic modules
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- A relation between the indicated sections on a smaller open set. -/
abbrev IsRelation (s : I → onOpen N U) (e : V ≤ U)
    (f : I → HolomorphicFunction E V) : Prop := Equation N s e f

/-- A tuple is minimal at a point if all coefficients of every relation
vanish there. This condition does not require coherence. -/
def MinimalAt (s : I → onOpen N U) (x : X) : Prop :=
  ∀ ⦃V : Opens X⦄ (e : V ≤ U) (hx : x ∈ V) ⦃f : I → HolomorphicFunction E V⦄,
    IsRelation s e f → ∀ i, f i ⟨x, hx⟩ = 0

theorem IsRelation.restrict {W : Opens X} {e : V ≤ U}
    {f : I → HolomorphicFunction E V} (h : IsRelation s e f) (i : W ≤ V) :
    IsRelation s (i.trans e) (fun j ↦ holomorphicRestrict i (f j)) := by
  exact Oka.Transfer.Equation.restrict N h i

theorem minimalAt_restrict (h : MinimalAt s x) (e : V ≤ U) :
    MinimalAt (fun i ↦ restrict N e (s i)) x := by
  intro W i hx f hf j
  apply h (i.trans e) hx
  change (∑ k, f k • restrict N i (restrict N e (s k))) = 0 at hf
  change (∑ k, f k • restrict N (i.trans e) (s k)) = 0
  simpa only [restrict_restrict] using hf

end HolomorphicModule

end ComplexGeometry
