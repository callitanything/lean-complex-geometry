module

public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations
public import ComplexGeometry.Sheaf.Module.Rank.LocalUnit

/-!
# A finite frame described by local generation and absence of relations
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- Local linear independence on all smaller open sets. -/
def Independent (s : I → onOpen N U) : Prop :=
  ∀ ⦃V : Opens X⦄ (e : V ≤ U) ⦃f : I → HolomorphicFunction E V⦄,
    IsRelation s e f → ∀ i, f i = 0

/-- A local frame specified by sections, including the empty frame
of the zero module. -/
def IsFreeTuple (s : I → onOpen N U) : Prop :=
  Generates N s ∧ Independent s

theorem IsFreeTuple.restrict (h : IsFreeTuple s) (e : V ≤ U) :
    IsFreeTuple (fun i ↦ HolomorphicModule.restrict N e (s i)) := by
  refine ⟨Generates.cut h.1 e, ?_⟩
  intro W i f hf j
  apply h.2 (i.trans e) (f := f) ?_ j
  change (∑ k, f k • HolomorphicModule.restrict N (i.trans e) (s k)) = 0
  change (∑ k, f k • HolomorphicModule.restrict N i (HolomorphicModule.restrict N e (s k))) = 0 at hf
  simpa only [restrict_restrict] using hf

theorem Independent.linearIndependent (h : Independent s) :
    LinearIndependent (HolomorphicFunction E U) s := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  apply h (le_refl U) (f := f) ?_ i
  change (∑ k, f k • restrict N (le_refl U) (s k)) = 0
  simpa using hf

end HolomorphicModule

end ComplexGeometry
