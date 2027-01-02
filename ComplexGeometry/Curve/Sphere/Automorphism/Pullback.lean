module

import ComplexGeometry.Curve.Degree.DegreeReparametrization
public import ComplexGeometry.Curve.Sphere.Automorphism.Coordinates
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear
import ComplexGeometry.Curve.Sphere.Automorphism.Forms
import ComplexGeometry.Curve.Sphere.LineBundle.Picard

/-!
# Every automorphism of the Riemann sphere is projective linear
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

/-- Transfer both coordinate sections through a single isomorphism of lines. -/
theorem exists_linearForms_of_equiv (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :
    ∃ a b c d : ℂ, ∀ z, HasHomogeneousCoordinates (f z)
      ((linearForm a b).val z) ((linearForm c d).val z) := by
  have hd : (hyperplane.pullback f.contMDiff).degree = 1 :=
    (hyperplane.degree_pullback_equiv f).trans degree_hyperplane
  obtain ⟨e⟩ := (picardClass_eq_iff (hyperplane.pullback f.contMDiff) hyperplane).mp
    (by rw [picardClass_eq_pow_degree _,hd,zpow_one])
  let s := e.sectionsEquiv (hyperplane.pullbackSections f.contMDiff (linearForm 1 0))
  let t := e.sectionsEquiv (hyperplane.pullbackSections f.contMDiff (linearForm 0 1))
  refine ⟨s.val infinity,s.val ↑(0 : ℂ),t.val infinity,t.val ↑(0 : ℂ),fun z ↦
    ⟨e.hom.val z,e.ne_zero z,?_⟩⟩
  rw [← eq_linearForm s,← eq_linearForm t]
  simp only [s,t,Iso.sectionsEquiv_apply,pullbackSections_apply, and_self]

theorem fractionalLinear_of_linearForms {f : RiemannSphere → RiemannSphere} {a b c d : ℂ}
    (hf : ∀ z, HasHomogeneousCoordinates (f z)
      ((linearForm a b).val z) ((linearForm c d).val z)) :
    ∃ h : a * d - b * c ≠ 0, f = fractionalLinear a b c d h := by
  have h : a * d - b * c ≠ 0 := by
    apply (commonZeros_linearForm_eq_empty_iff a b c d).mp
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨r,hr,h₁,h₂⟩ := hf z
    have ha := (mul_eq_zero.mp (h₁.symm.trans hz.1)).resolve_left hr
    have hb := (mul_eq_zero.mp (h₂.symm.trans hz.2)).resolve_left hr
    have hv : f z ∈ commonZeros (linearForm 1 0) (linearForm 0 1) := ⟨ha,hb⟩
    rw [(commonZeros_linearForm_eq_empty_iff 1 0 0 1).mpr (by norm_num)] at hv
    exact hv.elim
  refine ⟨h,funext fun z ↦ ?_⟩
  obtain ⟨r,_,h₁,h₂⟩ := hf z
  symm
  generalize f z = y at *
  induction y using OnePoint.rec with
  | infty =>
    exact (fractionalLinear_eq_infinity_iff h z).mpr (by rw [h₂]; simp)
  | coe w =>
    rw [fractionalLinear_eq_coe_iff,h₁,h₂,linearForm_coe,linearForm_coe]
    ring

theorem exists_fractionalLinear (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :
    ∃ (a b c d : ℂ) (h : a * d - b * c ≠ 0), (f : RiemannSphere → RiemannSphere) =
      fractionalLinear a b c d h := by
  obtain ⟨a,b,c,d,h⟩ := exists_linearForms_of_equiv f
  exact ⟨a,b,c,d,fractionalLinear_of_linearForms (f := f) h⟩

end ComplexGeometry.RiemannSphere
