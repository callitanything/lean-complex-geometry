module

public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Tensoring a line map with the identity of a line

Inserting a common frame preserves bijectivity on sections. Preferred
scalars for the tensor map are those of the original map.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (a : L.Hom K) (R : LineCocycle E M ν)

def Hom.tensorLeft : (R.tensor L).Hom (R.tensor K) :=
  ⟨a.val, by
    apply ((R.tensor L).mem_hom_iff_at_index (R.tensor K)).mpr
    intro x
    have hh := (L.mem_hom_iff_at_index K).mp a.property x
    apply hh.congr_of_eventuallyEq
    filter_upwards [(R.domain (R.indexAt x)).isOpen.mem_nhds (R.mem_domain x)] with y hy
    have hn := R.factor_ne_zero (R.mem_domain y) hy
    simp only [tensor, coeff, div_eq_mul_inv, mul_inv_rev]
    field_simp
  ⟩

@[simp] theorem Hom.tensorLeft_apply (x : M) : (a.tensorLeft R).val x = a.val x := by
  rfl

theorem Hom.tensorLeft_mapSections (s : R.sections) (t : L.sections) :
    (a.tensorLeft R).mapSections (R.tensorSections L s t) =
      R.tensorSections K s (a.mapSections t) := by
  apply Subtype.ext
  funext x
  change a.val x * (s.val x * t.val x) = s.val x * (a.val x * t.val x)
  ring

theorem Hom.bijective_tensorLeft_of_trivial (h : R.IsTrivial)
    (ha : Bijective a.mapSections) :
    Bijective (a.tensorLeft R).mapSections := by
  obtain ⟨e⟩ := R.isTrivial_iff_iso.mp h
  let eL : L.Iso (R.tensor L) := L.trivialTensor.symm.trans (e.tensor (Iso.refl L))
  let eK : K.Iso (R.tensor K) := K.trivialTensor.symm.trans (e.tensor (Iso.refl K))
  have hc (t : L.sections) : (a.tensorLeft R).mapSections (eL.sectionsEquiv t) =
      eK.sectionsEquiv (a.mapSections t) := by
    apply Subtype.ext
    funext x
    simp only [Iso.sectionsEquiv_apply, Hom.mapSections_apply, Hom.tensorLeft_apply]
    simp [eL, eK, Iso.trans_hom_apply, Iso.symm_hom_apply, trivialTensor, isoOfFactorEq, Iso.tensor, Iso.refl, mul_comm, mul_assoc]
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := eL.sectionsEquiv.surjective x
    obtain ⟨y, rfl⟩ := eL.sectionsEquiv.surjective y
    apply congrArg eL.sectionsEquiv
    apply ha.injective
    apply eK.sectionsEquiv.injective
    simpa only [← hc] using hxy
  · intro y
    obtain ⟨x, hx⟩ := ha.surjective (eK.sectionsEquiv.symm y)
    refine ⟨eL.sectionsEquiv x, ?_⟩
    rw [hc, hx, eK.sectionsEquiv.apply_symm_apply]

theorem Hom.bijective_tensorLeft_on (U : Opens M) (h : (R.restrict U).IsTrivial)
    (ha : Bijective (a.mapOn U)) :
    Bijective ((a.tensorLeft R).mapOn U) := by
  exact (a.pullback (contMDiff_subtypeVal (U := U))).bijective_tensorLeft_of_trivial
    (R.restrict U) h ha

end ComplexGeometry.LineCocycle
