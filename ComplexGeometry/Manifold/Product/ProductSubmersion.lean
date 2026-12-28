module

public import ComplexGeometry.Manifold.Product.ProductCharts
public import Mathlib.Geometry.Manifold.Submersion
import all Mathlib.Geometry.Manifold.Submersion

/-!
# A projection in a product covering gives a submersion
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

theorem isSubmersion_of_product_cover_base {𝕜 X Y B : Type*} {E F : Type u}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(𝕜, E) ∞ X] [TopologicalSpace Y] [ChartedSpace (E × F) Y]
    [IsManifold 𝓘(𝕜, E × F) ∞ Y]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(𝕜, F) ∞ B]
    {q : X × B → Y} {p : Y → B}
    (hq : IsLocalDiffeomorph (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) ∞ q)
    (hs : Surjective q) (he : p ∘ q = Prod.snd) :
    Manifold.IsSubmersion 𝓘(𝕜, E × F) 𝓘(𝕜, F) ∞ p := by
  classical
  apply Manifold.IsSubmersionOfComplement.isSubmersion (F := E)
  intro y
  obtain ⟨x, rfl⟩ := hs y
  let d := (hq x).localInverse
  let C : OpenPartialHomeomorph (X × B) (E × F) := chartAt (ModelProd E F) x
  let A : OpenPartialHomeomorph Y (E × F) := d.toOpenPartialHomeomorph.trans C
  have hy : q x ∈ A.source := by
    refine ⟨(hq x).localInverse_mem_source, ?_⟩
    have hh := (hq x).localInverse_left_inv (hq x).localInverse_mem_target
    change d (q x) ∈ C.source
    rw [hh]
    exact mem_chart_source (ModelProd E F) x
  have hA : A ∈ IsManifold.maximalAtlas 𝓘(𝕜, E × F) ∞ Y := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have hc : ContMDiffOn (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) ∞ C C.source := by
        have hh := (contMDiffOn_chart (I := (𝓘(𝕜, E).prod 𝓘(𝕜, F))) (n := ∞) (x := x))
        rw [modelWithCornersSelf_prod]
        exact hh
      exact hc.comp (d.contMDiffOn_toFun.mono (by intro z hz; exact hz.1)) (by
        intro z hz
        exact hz.2)
    · have hc : ContMDiffOn 𝓘(𝕜, E × F) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) ∞ C.symm C.target := by
        have hh := (contMDiffOn_chart_symm (I := (𝓘(𝕜, E).prod 𝓘(𝕜, F))) (n := ∞) (x := x))
        rw [modelWithCornersSelf_prod]
        exact hh
      exact d.contMDiffOn_invFun.comp (hc.mono (by intro z hz; exact hz.1)) (by
        intro z hz
        exact hz.2)
  have he' (w : X × B) : p (q w) = w.2 := congrFun he w
  apply Manifold.IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodComm 𝕜 E F) A (chartAt F x.2)
  · exact hy
  · rw [he']
    exact mem_chart_source _ _
  · exact hA
  · exact IsManifold.chart_mem_maximalAtlas _
  · intro z hz
    change p z ∈ (chartAt F x.2).source
    rw [← (hq x).localInverse_right_inv hz.1, he']
    exact hz.2.2
  · intro z hz
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      Function.comp_apply,
      ContinuousLinearEquiv.prodComm_apply] at *
    change chartAt F x.2 (p (A.symm z)) = z.2
    have hz' : z ∈ A.target := by
      simpa [OpenPartialHomeomorph.extend_target] using hz
    have hm : C.symm z ∈ d.target := hz'.2
    have hr := (hq x).localInverse_right_inv (d.map_target hm)
    rw [d.right_inv hm] at hr
    change chartAt F x.2 (p (d.symm (C.symm z))) = z.2
    change q (C.symm z) = d.symm.toPartialEquiv (C.symm z) at hr
    rw [← hr]
    have hh := congrFun he (C.symm z)
    change p (q (C.symm z)) = (C.symm z).2 at hh
    rw [hh]
    exact (chartAt F x.2).right_inv hz'.1.2

theorem isSubmersion_of_product_cover {𝕜 X Y : Type*} {E F : Type u}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(𝕜, E) ∞ X] [TopologicalSpace Y] [ChartedSpace (E × F) Y]
    [IsManifold 𝓘(𝕜, E × F) ∞ Y] {q : X × F → Y} {p : Y → F}
    (hq : IsLocalDiffeomorph (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) ∞ q)
    (hs : Surjective q) (he : p ∘ q = Prod.snd) :
    Manifold.IsSubmersion 𝓘(𝕜, E × F) 𝓘(𝕜, F) ∞ p :=
  isSubmersion_of_product_cover_base hq hs he

end ComplexGeometry
