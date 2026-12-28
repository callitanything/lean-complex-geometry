module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# Using finite relations to pass from a germ to a neighbourhood
-/

public section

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

/-- If every relation vanishes as a germ, then on one common neighbourhood
all relations vanish on every smaller open subset. -/
theorem independent_near_of_relations_zero (hc : IsCoherent N) (hx : x ∈ U)
    (h : ∀ ⦃V : Opens X⦄ (e : V ≤ U), x ∈ V →
      ∀ ⦃f : I → HolomorphicFunction E V⦄, IsRelation s e f →
        ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧ ∀ i, holomorphicRestrict k (f i) = 0) :
    ∃ (W : Opens X) (e : W ≤ U), x ∈ W ∧
      Independent (fun i ↦ restrict N e (s i)) := by
  classical
  obtain ⟨V, v, hxV, L, hL, G, hG, hgen⟩ := Oka.Transfer.solved N U hc s x hx
  let : Fintype L := hL
  choose D d hxD hD using fun l ↦ h v hxV (hG l)
  let W : Opens X := V ⊓ ⨅ l, D l
  have wV : W ≤ V := inf_le_left
  have wD (l : L) : W ≤ D l := inf_le_right.trans (iInf_le D l)
  have hxW : x ∈ W := by
    refine ⟨hxV, ?_⟩
    simp only [Opens.coe_iInf, Set.mem_iInter]
    exact hxD
  refine ⟨W, wV.trans v, hxW, ?_⟩
  intro Q q f hf i
  have hf' : IsRelation s (q.trans (wV.trans v)) f := by
    change (∑ j, f j • restrict N (q.trans (wV.trans v)) (s j)) = 0
    change (∑ j, f j • restrict N q (restrict N (wV.trans v) (s j))) = 0 at hf
    simpa only [restrict_restrict] using hf
  ext y
  obtain ⟨T, k, hyT, b, hb⟩ := hgen Q (q.trans wV) f hf' y.val y.property
  have hzero (l : L) : holomorphicRestrict (k.trans (q.trans wV)) (G l i) = 0 := by
    ext z
    have hzD : z.val ∈ D l := wD l (q (k z.property))
    have hh := congrArg (fun F : HolomorphicFunction E (D l) ↦ F ⟨z.val, hzD⟩) (hD l i)
    change (show HolomorphicFunction E V from G l i) ⟨z.val, d l hzD⟩ = 0 at hh
    change (show HolomorphicFunction E V from G l i) ⟨z.val, wV (q (k z.property))⟩ = 0
    exact hh
  have hz : holomorphicRestrict k (f i) = 0 := by
    change ρ (holomorphicStructureSheaf E X) k (f i) = 0
    rw [← hb i]
    simp only [show ∀ l, ρ (holomorphicStructureSheaf E X) (k.trans (q.trans wV)) (G l i) = 0
      from hzero, mul_zero, Finset.sum_const_zero]
  have hh := congrArg (fun z : HolomorphicFunction E T ↦ z ⟨y.val, hyT⟩) hz
  change f i y = 0 at hh
  exact hh

end HolomorphicModule

end ComplexGeometry
