module

public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations
public import ComplexGeometry.Sheaf.Open.Restriction.OpenModuleGerm
import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk
import ComplexGeometry.Sheaf.Module.Coordinates.TupleStalkBasis
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# Linear combinations on a stalk and relations on smaller open sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicModule

open CategoryTheory Opposite holomorphicGerms Oka.Transfer
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- The map from the free module on a tuple to the stalk. -/
def germCombination (s : I → onOpen N U) (hx : x ∈ U) :
    (I → holomorphicGerms E x) →ₗ[holomorphicGerms E x] moduleStalk N x :=
  Fintype.linearCombination _ fun i ↦ germMap N hx (s i)

theorem germCombination_apply (hx : x ∈ U) (a : I → holomorphicGerms E x) :
    germCombination s hx a = ∑ i, a i • germMap N hx (s i) :=
  Fintype.linearCombination_apply _ _ _

theorem IsRelation.mem_ker_germCombination {e : V ≤ U} {f : I → HolomorphicFunction E V}
    (h : IsRelation s e f) (hx : x ∈ V) :
    (fun i ↦ ofOpen E hx (f i)) ∈ (germCombination s (e hx)).ker := by
  change ∑ i, f i • HolomorphicModule.restrict N e (s i) = 0 at h
  rw [LinearMap.mem_ker, germCombination_apply]
  simpa only [map_sum,map_smulₛₗ,germMap_restrict,map_zero] using congrArg (germMap N hx) h

theorem surjective_germCombination (h : Oka.Stein.Thickening.Generates N s) (hx : x ∈ U) :
    Surjective (germCombination s hx) := by
  intro v
  obtain ⟨a,ha⟩ := exists_sum_moduleGerm h hx v
  exact ⟨a,(germCombination_apply hx a).trans ha⟩

theorem exists_relation_of_mem_ker_germCombination (e : V ≤ U) (hx : x ∈ V)
    {a : I → holomorphicGerms E x} (ha : a ∈ (germCombination s (e hx)).ker) :
    ∃ (W : Opens X) (j : W ≤ V) (hw : x ∈ W) (f : I → HolomorphicFunction E W),
      IsRelation s (j.trans e) f ∧ ∀ i, ofOpen E hw (f i) = a i := by
  rw [LinearMap.mem_ker, germCombination_apply] at ha
  obtain ⟨D,j,hd,f,hf⟩ := exists_common_ofOpen hx a
  have he : germMap N hd (∑ i, f i • restrict N (j.trans e) (s i)) = 0 := by
    rw [map_sum]
    simpa only [map_smulₛₗ,germMap_restrict,hf] using ha
  obtain ⟨W,hw,k,hk⟩ := germMap_eq_zero he
  refine ⟨W,k.trans j,hw,fun i ↦ holomorphicRestrict k (f i),?_,fun i ↦ ?_⟩
  · change ∑ i, holomorphicRestrict k (f i) • restrict N ((k.trans j).trans e) (s i) = 0
    simpa only [map_sum,map_smulₛₗ,restrict_restrict] using hk
  · rw [ofOpen_restrict, hf]

end ComplexGeometry.HolomorphicModule
