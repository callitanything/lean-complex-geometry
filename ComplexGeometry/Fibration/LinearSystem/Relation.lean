module

public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Relations among sections with coefficients on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι κ ν I : Type*} [Fintype I] {L : LineCocycle E X ι}
  {H : LineCocycle ℂ B ν} (A : LineCocycle ℂ B κ)
  (s : I → L.sections) (t : ((H.pullback hp).tensor L).sections)

/-- Reassociate the factors in the pullback of a twisted system. -/
def pullbackTwistAssoc (H : LineCocycle ℂ B ν) (L : LineCocycle E X ι) :
    (((A.tensor H).pullback hp).tensor L).Iso
      ((A.pullback hp).tensor ((H.pullback hp).tensor L)) :=
  (A.pullback hp).tensorAssoc (H.pullback hp) L

/-- The last section takes values in the extra twist by the line on
the base. Both terms of the relation are sections of the same bundle. -/
def relationMap :
    ((I → (A.tensor H).sections) × A.sections) →ₗ[ℂ] (((A.tensor H).pullback hp).tensor L).sections where
  toFun z := (∑ i, ((A.tensor H).pullback hp).tensorSections L
    ((A.tensor H).pullbackSections hp (z.1 i)) (s i)) -
      (pullbackTwistAssoc hp A H L).symm.sectionsEquiv
        ((A.pullback hp).tensorSections _ (A.pullbackSections hp z.2) t)
  map_add' z y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,LinearMap.add_apply,
      Finset.sum_add_distrib]
    abel
  map_smul' c z := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,LinearMap.smul_apply,
      ← Finset.smul_sum,smul_sub,RingHom.id_apply]
    congr 1
    apply Subtype.ext
    funext x
    exact mul_left_comm _ _ _

theorem relationMap_eq_zero_iff (w : I → (A.tensor H).sections) (a : A.sections) :
    relationMap hp A s t (w,a) = 0 ↔
      ∀ x, ∑ i, (w i).val (p x) * (s i).val x = a.val (p x) * t.val x := by
  rw [relationMap,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_zero,Subtype.ext_iff,funext_iff]
  simp only [Submodule.coe_sum,Finset.sum_apply,tensorSections_apply,pullbackSections_apply,
    Iso.sectionsEquiv_apply,Iso.symm_hom_apply]
  change (∀ x, _ = (1 : ℂ)⁻¹ * (a.val (p x) * t.val x)) ↔ _
  simp

end ComplexGeometry.LineCocycle
