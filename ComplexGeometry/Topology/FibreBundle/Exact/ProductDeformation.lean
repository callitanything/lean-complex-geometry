module

public import ComplexGeometry.Topology.FibreBundle.LocalProduct.FibreProductChart
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Deformation to a slice of a product chart
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F K : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace K] {p : C(X, B)} {U V W : Set B}

namespace FibreProductChart

variable (t : FibreProductChart p U F)

include t in
/-- Contract the projection of a test map while keeping its fibre coordinate. -/
theorem homotopic_into_fibre (hw : W ⊆ U) (f : C(K, ↥(p ⁻¹' W))) (y : W)
    (hf : ((p.restrictPreimage W).comp f).Homotopic (ContinuousMap.const K y)) :
    ∃ g : C(K, ↥(p ⁻¹' W)), f.Homotopic g ∧ ∀ x, p (g x).val = y.val := by
  obtain ⟨H⟩ := hf
  let j : C(↥(p ⁻¹' W), ↥(p ⁻¹' U)) :=
    ⟨fun x ↦ ⟨x.val, hw x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let F : K → F := fun x ↦ t.coord (j (f x))
  have hF : Continuous F := t.coord.continuous.comp (j.continuous.comp f.continuous)
  let B : unitInterval × K → U := fun q ↦ ⟨(H q).val, hw (H q).property⟩
  have hB : Continuous B := (continuous_subtypeVal.comp H.continuous).subtype_mk _
  let Q : unitInterval × K → ↥(p ⁻¹' U) := fun q ↦ t.e.symm (B q, F q.2)
  have hQ : Continuous Q := t.e.symm.continuous.comp (hB.prodMk (hF.comp continuous_snd))
  have hQW (q : unitInterval × K) : p (Q q).val ∈ W := by
    have hh := t.fst (Q q)
    have heq : (t.e (Q q)).1 = B q := by simp [Q]
    rw [heq] at hh
    change (H q).val = p (Q q).val at hh
    rw [← hh]
    exact (H q).property
  let J : C(unitInterval × K, ↥(p ⁻¹' W)) :=
    ⟨fun q ↦ ⟨(Q q).val, hQW q⟩, (continuous_subtypeVal.comp hQ).subtype_mk _⟩
  let g : C(K, ↥(p ⁻¹' W)) := J.comp ⟨fun x ↦ (1,x), continuous_const.prodMk continuous_id⟩
  refine ⟨g, ⟨⟨J, ?_, fun _ ↦ rfl⟩⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change (t.e.symm (B (0,x), t.coord (j (f x)))).val = (f x).val
    have hb : B (0,x) = (t.e (j (f x))).1 := by
      apply Subtype.ext
      change ((H (0,x)).val) = (t.e (j (f x))).1.val
      rw [H.apply_zero]
      change p (f x).val = (t.e (j (f x))).1.val
      exact (t.fst (j (f x))).symm
    rw [hb]
    exact congrArg Subtype.val (t.e.symm_apply_apply (j (f x)))
  · intro x
    change p (Q (1,x)).val = y.val
    have hh := t.fst (Q (1,x))
    have heq : (t.e (Q (1,x))).1 = B (1,x) := by simp [Q]
    rw [heq] at hh
    change (H (1,x)).val = p (Q (1,x)).val at hh
    rw [H.apply_one] at hh
    exact hh.symm

theorem homotopic_slice_coord [ContractibleSpace ↥U] (y : U) :
    (ContinuousMap.id _).Homotopic ((t.slice y).comp t.coord) := by
  obtain ⟨y₀, H₀⟩ := id_nullhomotopic ↥U
  have Hy : (ContinuousMap.const ↥U y).Homotopic (ContinuousMap.const ↥U y₀) := by
    simpa using H₀.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const ↥U y))
  obtain ⟨H⟩ := H₀.trans Hy.symm
  let B : C(unitInterval × ↥(p ⁻¹' U), ↥U) :=
    ⟨fun q ↦ H (q.1, (t.e q.2).1),
      H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp (t.e.continuous.comp continuous_snd)))⟩
  let J : C(unitInterval × ↥(p ⁻¹' U), ↥(p ⁻¹' U)) :=
    ⟨fun q ↦ t.e.symm (B q, t.coord q.2),
      t.e.symm.continuous.comp (B.continuous.prodMk (t.coord.continuous.comp continuous_snd))⟩
  refine ⟨⟨J, ?_, ?_⟩⟩
  · intro x
    change t.e.symm (H (0,(t.e x).1), t.coord x) = x
    rw [H.apply_zero]
    exact t.e.symm_apply_apply x
  · intro x
    change t.e.symm (H (1,(t.e x).1), t.coord x) = t.slice y (t.coord x)
    rw [H.apply_one]
    rfl

end FibreProductChart

end ComplexGeometry
