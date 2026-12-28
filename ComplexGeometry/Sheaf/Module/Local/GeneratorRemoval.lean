module

public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations

/-!
# Removing a generator from a relation with a unit coefficient
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- A relation whose distinguished coefficient is invertible makes
that generator redundant over the whole open set. -/
theorem generates_omit_of_isUnit (hg : Generates N s) {f : I → HolomorphicFunction E U}
    (hf : IsRelation s le_rfl f) (j : I) (hj : IsUnit (f j)) :
    Generates N (fun i : {i : I // i ≠ j} ↦ s i.val) := by
  classical
  intro T i t p hp
  obtain ⟨W, k, hpW, ht⟩ := hg i t p hp
  refine ⟨W, k, hpW, ?_⟩
  apply (Submodule.span_le.mpr ?_) ht
  rintro _ ⟨l, rfl⟩
  by_cases hl : l = j
  · subst l
    let P := spanAt N (fun i : {i : I // i ≠ j} ↦ s i.val) (k.trans i)
    have hu : IsUnit (holomorphicRestrict (k.trans i) (f j)) := hj.map _
    apply (P.smul_mem_iff_of_isUnit hu).mp
    have hr := Oka.Transfer.Equation.restrict N hf (k.trans i)
    have he : (∑ l, holomorphicRestrict (k.trans i) (f l) •
        rst N (k.trans i) (s l)) = 0 := by
      change (∑ l, holomorphicRestrict (k.trans i) (f l) •
        rst N ((k.trans i).trans le_rfl) (s l)) = 0 at hr
      exact hr
    have hsum : (∑ l ∈ Finset.univ.erase j, holomorphicRestrict (k.trans i) (f l) •
        rst N (k.trans i) (s l)) ∈ P := by
      apply Submodule.sum_mem
      intro l hl
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, rfl⟩
    have heq := Finset.sum_erase_add Finset.univ
      (fun l ↦ holomorphicRestrict (k.trans i) (f l) • rst N (k.trans i) (s l))
      (Finset.mem_univ j)
    rw [he] at heq
    have heq' : holomorphicRestrict (k.trans i) (f j) • rst N (k.trans i) (s j) =
        -(∑ l ∈ Finset.univ.erase j, holomorphicRestrict (k.trans i) (f l) •
          rst N (k.trans i) (s l)) := eq_neg_of_add_eq_zero_right heq
    rw [heq']
    exact Submodule.neg_mem _ hsum
  · exact Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

theorem generates_omit_near (hg : Generates N s)
    (e : V ≤ U) (hx : x ∈ V) {f : I → HolomorphicFunction E V}
    (hf : IsRelation s e f) (j : I) (hj : f j ⟨x, hx⟩ ≠ 0) :
    ∃ (W : Opens X) (i : W ≤ U), x ∈ W ∧
      Generates N (fun k : {k : I // k ≠ j} ↦ restrict N i (s k.val)) := by
  let A : Set V := {y | f j y ≠ 0}
  have hA : IsOpen A := isOpen_ne.preimage (f j).property.continuous
  let W : Opens X := ⟨Subtype.val '' A, V.isOpen.isOpenMap_subtypeVal _ hA⟩
  have hWV : W ≤ V := by rintro y ⟨z, hz, rfl⟩; exact z.property
  have hxW : x ∈ W := ⟨⟨x, hx⟩, hj, rfl⟩
  have hu : IsUnit (holomorphicRestrict hWV (f j)) := by
    rw [isUnit_holomorphicFunction_iff]
    intro y
    obtain ⟨z, hz, hzy⟩ := y.property
    simpa only [holomorphicRestrict_apply] using (show f j ⟨y.val, hWV y.property⟩ ≠ 0 by
      have : (⟨y.val, hWV y.property⟩ : V) = z := Subtype.ext hzy.symm
      rw [this]
      exact hz)
  have hrel : IsRelation (fun l ↦ restrict N e (s l)) le_rfl f := by
    change (∑ l, f l • rst N le_rfl (restrict N e (s l))) = 0
    change (∑ l, f l • restrict N e (s l)) = 0 at hf
    simpa only [rst_id] using hf
  have hr := IsRelation.restrict hrel hWV
  have hr' : IsRelation (fun l ↦ restrict N (hWV.trans e) (s l)) le_rfl
      (fun l ↦ holomorphicRestrict hWV (f l)) := by
    change (∑ l, holomorphicRestrict hWV (f l) •
      rst N le_rfl (restrict N (hWV.trans e) (s l))) = 0
    change (∑ l, holomorphicRestrict hWV (f l) •
      restrict N hWV (restrict N e (s l))) = 0 at hr
    simpa only [rst_id, restrict_restrict] using hr
  exact ⟨W, hWV.trans e, hxW,
    generates_omit_of_isUnit (hg.cut (hWV.trans e)) hr' j hu⟩

end HolomorphicModule

end ComplexGeometry
