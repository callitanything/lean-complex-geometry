module

public import ComplexGeometry.Topology.FibreBundle.Transport.FibrePathLift
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.TubeHomeomorph

/-!
# Fibre transport and restriction to an open set
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U : Opens B} {a b : U} {γ : Path a b}

namespace FibrePathLift

set_option backward.isDefEq.respectTransparency false

/-- Regard transport over a path in an open set as transport in its preimage. -/
theorem exists_in_tube (T : FibrePathLift p (γ.map continuous_subtypeVal)) :
    ∃ S : FibrePathLift (p.restrictPreimage U) γ,
      S.last.comp (tubeFibreHomeomorph p.continuous a).toContinuousMap =
      (tubeFibreHomeomorph p.continuous b).toContinuousMap.comp T.last := by
  let e := tubeFibreHomeomorph p.continuous a
  let H : C(I × ↥((p.restrictPreimage U) ⁻¹' {a}), X) :=
    T.lift.comp ⟨fun z ↦ (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  have hH (z : I × ↥((p.restrictPreimage U) ⁻¹' {a})) : p (H z) ∈ U := by
    change p (T.lift (z.1, e.symm z.2)) ∈ U
    rw [T.over]
    exact (γ z.1).property
  let L : C(I × ↥((p.restrictPreimage U) ⁻¹' {a}), ↥(p ⁻¹' U)) :=
    ⟨fun z ↦ ⟨H z, hH z⟩, H.continuous.subtype_mk hH⟩
  let S : FibrePathLift (p.restrictPreimage U) γ := {
    lift := L
    start := by
      intro x
      apply Subtype.ext
      exact T.start (e.symm x)
    bij := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · intro x _
        apply Subtype.ext
        exact T.over t (e.symm x)
      · intro x _ y _ hxy
        apply e.symm.injective
        apply (T.bij t).2.1 (mem_univ _) (mem_univ _)
        exact congrArg Subtype.val hxy
      · intro y hy
        have hy' : p y.val = (γ t).val := congrArg Subtype.val hy
        obtain ⟨z, _, hz⟩ := (T.bij t).2.2 hy'
        refine ⟨e z, mem_univ _, ?_⟩
        apply Subtype.ext
        change T.lift (t, e.symm (e z)) = y.val
        rw [e.symm_apply_apply]
        exact hz }
  refine ⟨S, ?_⟩
  ext x
  change T.lift (1, e.symm (e x)) = T.lift (1, x)
  rw [e.symm_apply_apply]

/-- Forget the restriction to the open set. -/
theorem exists_from_tube (S : FibrePathLift (p.restrictPreimage U) γ) :
    ∃ T : FibrePathLift p (γ.map continuous_subtypeVal),
      S.last.comp (tubeFibreHomeomorph p.continuous a).toContinuousMap =
      (tubeFibreHomeomorph p.continuous b).toContinuousMap.comp T.last := by
  let e := tubeFibreHomeomorph p.continuous a
  let H : C(I × ↥(p ⁻¹' {a.val}), ↥(p ⁻¹' U)) :=
    S.lift.comp ⟨fun z ↦ (z.1, e z.2),
      continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  let L : C(I × ↥(p ⁻¹' {a.val}), X) := (ContinuousMap.subtypeVal _).comp H
  let T : FibrePathLift p (γ.map continuous_subtypeVal) := {
    lift := L
    start := by
      intro x
      exact congrArg Subtype.val (S.start (e x))
    bij := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · intro x _
        exact congrArg Subtype.val (S.over t (e x))
      · intro x _ y _ hxy
        apply e.injective
        apply (S.bij t).2.1 (mem_univ _) (mem_univ _)
        exact Subtype.ext hxy
      · intro y hy
        have hU : p y ∈ U := by rw [hy]; exact (γ t).property
        let yu : ↥(p ⁻¹' U) := ⟨y, hU⟩
        have hyu : (p.restrictPreimage U) yu = γ t := Subtype.ext hy
        obtain ⟨z, _, hz⟩ := (S.bij t).2.2 hyu
        refine ⟨e.symm z, mem_univ _, ?_⟩
        change (S.lift (t, e (e.symm z))).val = y
        rw [e.apply_symm_apply]
        exact congrArg Subtype.val hz }
  refine ⟨T, ?_⟩
  ext x
  rfl

end FibrePathLift

end ComplexGeometry
