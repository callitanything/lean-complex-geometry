module

import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
public import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# Derivatives at the zeros of a map from the canonical line under reparametrization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι}

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  {f : Y → B} (hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f) (w : (canonicalLine ℂ B).Hom L)

/-- Pull back a map from the canonical line along an unramified map. -/
def pullbackCanonicalHom : (canonicalLine ℂ Y).Hom (L.pullback hf.contMDiff) :=
  (w.pullback hf.contMDiff).comp (jacobianIso hf).symm.hom

theorem pullbackCanonicalHom_zero_iff (y : Y) :
    (pullbackCanonicalHom hf w).val y = 0 ↔ w.val (f y) = 0 := by
  rw [pullbackCanonicalHom,Hom.comp_apply,mul_eq_zero]
  exact or_iff_left ((jacobianIso hf).symm.ne_zero y)

theorem jacobianIso_apply_curve (y : Y) :
    (jacobianIso hf).hom.val y = modelDifferential ℂ ℂ f y 1 := by
  change mapJacobian ℂ f y (f y) y = mfderiv 𝓘(ℂ) 𝓘(ℂ) f y (1 : ℂ)
  rw [mapJacobian,jacobian,ContinuousLinearMap.det,LinearMap.det_ring,
    ((hf.contMDiff y).mdifferentiableAt (by simp)).mfderiv_abuse]
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

/-- At a zero the two changes of parameter cancel. -/
theorem sectionDifferential_pullbackCanonicalHom (y : Y) (hy : w.val (f y) = 0) :
    sectionDifferential (pullbackCanonicalHom hf w) y 1 =
      sectionDifferential w (f y) 1 := by
  have hn := (jacobianIso hf).ne_zero y
  have h : sectionDifferential (w.pullback hf.contMDiff) y 1 =
      sectionDifferential w (f y) (modelDifferential ℂ ℂ f y 1) :=
    sectionDifferential_pullback hf.contMDiff w y 1
  have hz : (w.pullback hf.contMDiff).val y = 0 := hy
  rw [pullbackCanonicalHom,sectionDifferential_comp,hz,zero_mul,zero_add,
    Iso.symm_hom_apply,h,← jacobianIso_apply_curve hf]
  have he := (sectionDifferential w (f y)).map_smul ((jacobianIso hf).hom.val y) (1 : ℂ)
  rw [smul_eq_mul,mul_one,smul_eq_mul] at he
  rw [he,inv_mul_cancel_left₀ hn]

end LineCocycle

end ComplexGeometry
