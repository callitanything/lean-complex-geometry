module

public import ComplexGeometry.Sheaf.Period.Rational.RationalParallel
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductCohomology
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# Detection of local sections by their values on regular fibers
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

theorem eq_zero_of_rationalValue_eq_zero (h : HasProductBasis p U)
    (s : S (constantImage p ℚ 1).obj U) (hs : ∀ a : U, rationalValue p J a s = 0) :
    s = 0 := by
  classical
  unfold HasProductBasis at h
  have hl (a : U) : ∃ W : Opens B, ∃ e : W ≤ U, a.val ∈ W ∧ res _ e s = 0 := by
    obtain ⟨V, v, ha, z, hz⟩ := exists_local_project p J s a.val a.property
    obtain ⟨W, w, hb, hc, ⟨t⟩⟩ := h v ⟨a.val, ha⟩
    let e : W ≤ U := w.trans v
    let aW : W := ⟨a.val, hb⟩
    let z' := res _ (show Opens.comap p W ≤ Opens.comap p V from fun _ hx ↦ w hx) z
    have hz' : project p J W z' = res _ e s := by
      rw [project_res p J w, hz, res_res]
    let : ContractibleSpace ↥W := hc
    have hv : cycleAt p J aW z' = 0 := by
      rw [← rationalValue_of_project p J s e aW hz']
      exact hs a
    have ht : tubeClass p J W z' = 0 := by
      apply (t.bijective_pullback_inclusionInTube aW 1).1
      simpa [cycleAt] using hv
    obtain ⟨q, hq⟩ := (rationalOpenClass_eq_zero_iff J
      (locallyContractible_open (Opens.comap p W)) z').mp ht
    refine ⟨W, e, hb, ?_⟩
    rw [← hz', ← hq, project_boundary]
  choose D e ha he using hl
  apply TopCat.Sheaf.eq_of_locally_eq' (constantImage p ℚ 1) D U (fun a ↦ homOfLE (e a)) ?_ s 0
  · intro a
    change res (constantImage p ℚ 1).obj (e a) s = res (constantImage p ℚ 1).obj (e a) 0
    rw [he a, map_zero]
  · intro x hx
    rw [Opens.mem_iSup]
    exact ⟨⟨x, hx⟩, ha ⟨x, hx⟩⟩

theorem injective_rationalFiberValues (h : HasProductBasis p U) :
    Function.Injective (rationalFiberValues p J U) := by
  intro s t hst
  apply sub_eq_zero.mp
  apply eq_zero_of_rationalValue_eq_zero p J h
  intro a
  rw [sub_eq_add_neg, rationalValue_add]
  have hh := congrArg (fun q : parallelFiberClasses p U 1 ↦ q.val a) hst
  change rationalValue p J a s = rationalValue p J a t at hh
  have hn : rationalValue p J a (-t) = -rationalValue p J a t := by
    have hz := rationalValue_add p J a t (-t)
    rw [add_neg_cancel, rationalValue_zero] at hz
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hz.symm)
  rw [hn, hh, add_neg_cancel]

end DirectImage

end ComplexGeometry
