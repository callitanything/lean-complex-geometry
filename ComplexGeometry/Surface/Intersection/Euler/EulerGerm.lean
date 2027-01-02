module

import ComplexGeometry.Surface.Intersection.Euler.LocalProduct
import ComplexGeometry.Surface.Orientation.Coordinates
import ComplexGeometry.Manifold.Immersion.EquationRetraction
public import ComplexGeometry.LineBundle.Euler.DefiningEuler
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometry.Topology.Cohomology.Linear.RetractClass
public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup
public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# The local intersection of a smooth curve with the fiber of a retraction
-/

public section

open CategoryTheory TauCeti Set Function Module Filter
open scoped Manifold ContDiff MonoidalCategory TensorProduct Topology TauCeti.ComplexManifold

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.LineCocycle.IsDefiningSection

open Singular Singular.Supported

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {M : ModuleCat.{0} ℤ}
  (μ : M ⊗ integerCoefficients.{0} ⟶ M) (hμ : ∀ x : M, μ (x ⊗ₜ (1 : ULift.{0} ℤ)) = x)
  {U : Set X} {f : C(B,X)} {L : LineCocycle E X ι} {s : L.sections}
  (hs : IsDefiningSection s (range f)) (hu : range f ⊆ U)
  (r : C(U,B)) (hr : LeftInverse r (intoSubset f hu)) {b : B}

theorem exists_open_restriction {Z : Type} [TopologicalSpace Z] {W : Set Z} (hW : IsOpen W)
    {x : W} {P : W → Prop} (h : ∀ᶠ t in 𝓝 x, P t) :
    ∃ V : Set Z, IsOpen V ∧ x.val ∈ V ∧ ∃ hv : V ⊆ W,
      ∀ t : V, P (ContinuousMap.inclusion hv t) := by
  obtain ⟨A,hA,hAo,hx⟩ := mem_nhds_iff.mp h
  refine ⟨Subtype.val '' A, hW.isOpenMap_subtypeVal _ hAo, mem_image_of_mem _ hx,
    image_subset_iff.mpr (fun t _ ↦ t.property), ?_⟩
  intro t
  obtain ⟨u,hu,he⟩ := t.property
  apply hA
  exact mem_of_eq_of_mem (Subtype.ext he.symm) hu

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] (hd : finrank ℂ E = 2)

include hμ hd in
theorem localEval_retraction (hU : IsOpen U)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f b) {g : X → B}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (f b)) (hgf : ∀ᶠ y in 𝓝 b, g (f y) = y)
    (heq : r =ᶠ[𝓝 (intoSubset f hu b)] g ∘ Subtype.val)
    (v : Supported {b} M 2) :
    localEval ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv
        (intoSubset f hu b) 4).symm (complexFundamentalOrientation X (r := 1) hd (f b)))
      (cup μ (show 2 + 2 = 4 from rfl) (isClosed_singleton.preimage r.continuous)
        ((isCompact_range f.continuous).isClosed.preimage continuous_subtypeVal)
        (preimage_inter_range f hu r hr b) (fromPoint r v) (Supported.restrict U hs.relativeEuler)) =
      localEval (complexHomologicalOrientation B b) v := by
  let k := L.indexAt (f b)
  have hx : f b ∈ L.domain k := L.mem_domain _
  have hφ := mem_chart_source E (f b)
  have hb := mem_chart_source ℂ b
  have hv : Tendsto (Subtype.val : U → X) (𝓝 (intoSubset f hu b)) (𝓝 (f b)) :=
    continuous_subtypeVal.tendsto _
  have h' : ∀ᶠ t in 𝓝 (intoSubset f hu b), r t = g t.val ∧ t.val ∈ L.domain k ∧
      t.val ∈ (chartAt E (f b)).source ∧ r t ∈ (chartAt ℂ b).source := by
    have ht := r.continuous.tendsto (intoSubset f hu b)
    rw [hr b] at ht
    exact heq.and ((hv.eventually ((L.domain k).isOpen.mem_nhds hx)).and
      ((hv.eventually ((chartAt E (f b)).open_source.mem_nhds hφ)).and
        (ht.eventually ((chartAt ℂ b).open_source.mem_nhds hb))))
  obtain ⟨V,hV,hbV,hi,hp⟩ := exists_open_restriction hU h'
  change f b ∈ V at hbV
  let j := ContinuousMap.inclusion hi
  let y : V := ⟨f b,hbV⟩
  have hj : j ⁻¹' {intoSubset f hu b} ⊆ {y} := fun w hw ↦
    Subtype.ext (congrArg (Subtype.val : U → X) (show j w = intoSubset f hu b from hw))
  have hVφ : V ⊆ (chartAt E (f b)).source := fun w hw ↦ (hp ⟨w,hw⟩).2.2.1
  have hVk : ∀ w : V, (j w).val ∈ L.domain k := fun w ↦ (hp w).2.1
  have hVz : ∀ w : V, r (j w) ∈ (chartAt ℂ b).source := fun w ↦ (hp w).2.2.2
  let z : C(V,ℂ) := ⟨fun w ↦ chartAt ℂ b (r (j w)) - chartAt ℂ b b,
    ((chartAt ℂ b).continuousOn.comp_continuous (r.comp j).continuous hVz).sub continuous_const⟩
  let t : C(V,ℂ) := ⟨fun w ↦ L.coeff s.val k w.val, continuous_iff_continuousAt.mpr
    fun w ↦ (hs.equation (show w.val ∈ L.domain k from hVk w)).regular.continuousAt.comp
      (continuous_subtypeVal.continuousAt (x := w))⟩
  have hn : (z.prodMk t) ⁻¹' {0} ⊆ {y} := by
    intro w hw
    have he : z w = 0 ∧ t w = 0 := Prod.mk.inj (mem_singleton_iff.mp hw)
    apply hj
    exact preimage_inter_range f hu r hr b
      ⟨(chartAt ℂ b).injOn (hVz w) hb (sub_eq_zero.mp he.1),
        (hs.equation (hVk w)).zero_iff.mp he.2⟩
  have h0 : z.prodMk t y = 0 := by
    apply Prod.ext
    · change chartAt ℂ b (r (intoSubset f hu b)) - chartAt ℂ b b = 0
      rw [hr b, sub_self]
    · exact (hs.equation hx).zero_iff.mpr (mem_range_self b)
  let o := complexFundamentalOrientation X (r := 1) hd (f b)
  let o' := (hV.isOpenEmbedding_subtypeVal.localOrientationEquiv y 4).symm o
  refine hs.localEval_of_planeChart μ hμ hu r hr j hj _ o'
    (hU.localHomologyMap_inclusion_localOrientationEquiv_symm hV hi hbV o hj)
    z t hVz (fun _ ↦ rfl) hVk (fun _ ↦ rfl) hn ?_ v
  obtain ⟨A,hA,ha⟩ := hasFDerivAt_retraction_equation hf hg hgf (hs.equation hx) hd
  refine surface_localOrientation hd hV hbV hVφ (z.prodMk t) hn h0 ?_ hA ha
  intro w
  rw [(chartAt E (f b)).left_inv (hVφ w.property), ← show r (j w) = g w.val from (hp w).1]
  rfl

end ComplexGeometry.LineCocycle.IsDefiningSection
