module

import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.LineBundle.Tensor.Map
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# Preferred-frame differentials of products and line maps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}

theorem modelDifferential_coeff (s : L.sections) {x : X} {j : ι} (hj : x ∈ L.domain j) (v : E) :
    modelDifferential E ℂ (L.coeff s.val j) x v =
      L.factor (L.indexAt x) j x * sectionDifferential s x v +
      s.val x * modelDifferential E ℂ (L.factor (L.indexAt x) j) x v := by
  let k := L.indexAt x
  have ho := ((L.domain k).isOpen.inter (L.domain j).isOpen).mem_nhds
    (show x ∈ _ from ⟨L.mem_domain x,hj⟩)
  have he : L.coeff s.val j =ᶠ[𝓝 x] L.factor k j * L.coeff s.val k := by
    filter_upwards [ho] with y hy
    exact L.coeff_change s.val hy.1 hy.2
  have ha := (L.regular k j x ⟨L.mem_domain x,hj⟩).contMDiffAt ho
  have hb := (L.mem_sections_iff_at_index.mp s.property) x
  have h : modelDifferential E ℂ (L.coeff s.val j) x v =
      modelDifferential E ℂ (L.factor k j * L.coeff s.val k) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [h,modelDifferential_mul ha hb,L.coeff_indexAt]
  rfl

theorem sectionDifferential_tensorSections (s : L.sections) (t : K.sections) (x : X) (v : E) :
    sectionDifferential (L.tensorSections K s t) x v =
      s.val x * sectionDifferential t x v + t.val x * sectionDifferential s x v := by
  have he : (L.tensor K).coeff (L.tensorSections K s t).val ((L.tensor K).indexAt x) =
      L.coeff s.val (L.indexAt x) * K.coeff t.val (K.indexAt x) :=
    funext (L.tensor_coeff_mul K s.val t.val (L.indexAt x) (K.indexAt x))
  unfold sectionDifferential
  rw [he,modelDifferential_mul (L.mem_sections_iff_at_index.mp s.property x)
    (K.mem_sections_iff_at_index.mp t.property x),L.coeff_indexAt,K.coeff_indexAt]

theorem sectionDifferential_mapSections (w : L.Hom K) (s : L.sections) (x : X) (v : E) :
    sectionDifferential (w.mapSections s) x v =
      w.val x * sectionDifferential s x v + s.val x * sectionDifferential w x v := by
  let H := L.homLine K
  have he : K.coeff (w.mapSections s).val (K.indexAt x) =ᶠ[𝓝 x]
      H.coeff w.val (H.indexAt x) * L.coeff s.val (L.indexAt x) := by
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    rw [Pi.mul_apply,show H.indexAt x = (L.indexAt x,K.indexAt x) from rfl,homLine_coeff]
    simp only [coeff,Hom.mapSections_apply]
    field_simp
  have h : sectionDifferential (w.mapSections s) x v = modelDifferential E ℂ
      (H.coeff w.val (H.indexAt x) * L.coeff s.val (L.indexAt x)) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [h,modelDifferential_mul (H.mem_sections_iff_at_index.mp w.property x)
    (L.mem_sections_iff_at_index.mp s.property x),H.coeff_indexAt,L.coeff_indexAt]
  rfl

theorem sectionDifferential_tensorLeft {ν : Type*} (w : L.Hom K) (R : LineCocycle E X ν) (x : X) :
    sectionDifferential (w.tensorLeft R) x = sectionDifferential w x := by
  let P := (R.tensor L).homLine (R.tensor K)
  let H := L.homLine K
  have he : P.coeff (w.tensorLeft R).val (P.indexAt x) =ᶠ[𝓝 x]
      H.coeff w.val (H.indexAt x) := by
    filter_upwards [(R.domain (R.indexAt x)).isOpen.mem_nhds (R.mem_domain x)] with y hy
    have hn := R.factor_ne_zero (R.mem_domain y) hy
    change ((R.tensor L).homLine (R.tensor K)).coeff w.val
      (((R.tensor L).indexAt x),((R.tensor K).indexAt x)) y =
        (L.homLine K).coeff w.val (L.indexAt x,K.indexAt x) y
    rw [homLine_coeff,homLine_coeff]
    simp only [coeff,tensor]
    field_simp
  exact congrArg ContinuousLinearMap.toLinearMap
    (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)))

end LineCocycle

end ComplexGeometry
