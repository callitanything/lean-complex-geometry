module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# Recognizing a frame by local bijectivity of the expansion maps
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

theorem isFreeTuple_of_locally_bijective
    (hb : ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ ∀ (V : Opens X) (e : V ≤ U), V ≤ W →
      Function.Bijective (fun f : I → HolomorphicFunction E V ↦
        ∑ i, f i • restrict N e (s i))) : IsFreeTuple s := by
  classical
  constructor
  · intro V e t x hx
    obtain ⟨W, hw, hW⟩ := hb x (e hx)
    let T : Opens X := V ⊓ W
    have ht : x ∈ T := ⟨hx, hw⟩
    let k : T ≤ V := inf_le_left
    obtain ⟨a, ha⟩ := (hW T (k.trans e) inf_le_right).surjective (restrict N k t)
    refine ⟨T, k, ht, ?_⟩
    change rst N k t ∈ Oka.Stein.Thickening.spanAt N s (k.trans e)
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨a, ?_⟩
    exact ha
  · intro V e f hf i
    ext z
    obtain ⟨W, hw, hW⟩ := hb z.val (e z.property)
    let T : Opens X := V ⊓ W
    have hz : z.val ∈ T := ⟨z.property, hw⟩
    let k : T ≤ V := inf_le_left
    have hr := hf.restrict k
    change (∑ j, holomorphicRestrict k (f j) • restrict N (k.trans e) (s j)) = 0 at hr
    have hcoeff : (fun j ↦ holomorphicRestrict k (f j)) = 0 := by
      apply (hW T (k.trans e) inf_le_right).injective
      change (∑ j, holomorphicRestrict k (f j) • restrict N (k.trans e) (s j)) = _
      simpa using hr
    have hi := congrFun hcoeff i
    have he := congrArg (fun q : HolomorphicFunction E T ↦ q ⟨z.val, hz⟩) hi
    exact he

end HolomorphicModule

end ComplexGeometry
