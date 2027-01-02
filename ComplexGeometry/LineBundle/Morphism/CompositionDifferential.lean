module

public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# Differentiating the coefficients of composed and pulled-back line maps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X F Y ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {L : LineCocycle E X ι}
  {K : LineCocycle E X κ} {P : LineCocycle E X ν}

theorem sectionDifferential_comp (w : K.Hom P) (u : L.Hom K) (x : X) (v : E) :
    sectionDifferential (w.comp u) x v =
      w.val x * sectionDifferential u x v + u.val x * sectionDifferential w x v := by
  have he : (L.homLine P).coeff (w.comp u).val ((L.homLine P).indexAt x) =ᶠ[𝓝 x]
      (K.homLine P).coeff w.val ((K.homLine P).indexAt x) *
        (L.homLine K).coeff u.val ((L.homLine K).indexAt x) := by
    filter_upwards [(K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)] with y hy
    have hn := K.factor_ne_zero (K.mem_domain y) hy
    change (L.homLine P).coeff (w.comp u).val (L.indexAt x,P.indexAt x) y =
      (K.homLine P).coeff w.val (K.indexAt x,P.indexAt x) y *
        (L.homLine K).coeff u.val (L.indexAt x,K.indexAt x) y
    rw [homLine_coeff,homLine_coeff,homLine_coeff]
    simp only [coeff,Hom.comp_apply]
    field_simp
  have h : sectionDifferential (w.comp u) x v = modelDifferential E ℂ
      ((K.homLine P).coeff w.val ((K.homLine P).indexAt x) *
        (L.homLine K).coeff u.val ((L.homLine K).indexAt x)) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [h,modelDifferential_mul ((K.homLine P).mem_sections_iff_at_index.mp w.property x)
    ((L.homLine K).mem_sections_iff_at_index.mp u.property x),coeff_indexAt,coeff_indexAt]
  rfl

theorem sectionDifferential_pullback {f : Y → X}
    (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f) (s : L.sections) (y : Y) (v : F) :
    sectionDifferential (L.pullbackSections hf s) y v =
      sectionDifferential s (f y) (modelDifferential F E f y v) := by
  have h := mfderiv_comp y
    ((L.mem_sections_iff_at_index.mp s.property (f y)).mdifferentiableAt (by simp))
    ((hf y).mdifferentiableAt (by simp))
  exact DFunLike.congr_fun h v

end LineCocycle

end ComplexGeometry
