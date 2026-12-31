module

public import ComplexGeometry.Curve.Germ.CurveGermLength
public import ComplexGeometry.LineBundle.Section.OnSubset.RestrictionGerm
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import ComplexGeometry.Curve.Germ.CurveDivisibility

/-!
# Intersection as order on a smooth branch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] {i : B → M} {b : B}
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem IsolatedCommonZeroAt.vanishingOrder_ne_top
    (h : IsolatedCommonZeroAt s t (i b)) (hs : ∀ᶠ z in 𝓝 b, s.val (i z) = 0)
    (hn : ∀ᶠ z in 𝓝[≠] b, i z ≠ i b) :
    (K.pullback hi).vanishingOrder (K.pullbackSections hi t) b ≠ ⊤ := by
  intro hh
  have ht : ∀ᶠ z in 𝓝 b, t.val (i z) = 0 :=
    ((K.pullback hi).vanishingOrder_eq_top _).mp hh
  have : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := (hn.and
    (((hi b).continuousAt.eventually h).and (hs.and ht) |>.filter_mono nhdsWithin_le_nhds)).exists
  exact hz (h₁ h₂ h₃)

namespace IsDefiningSection

variable [IsManifold 𝓘(ℂ) ∞ B] (hs : IsDefiningSection s (range i))
  (he : Topology.IsEmbedding i)

include hs he in
theorem isolatedCommonZeroAt_iff :
    IsolatedCommonZeroAt s t (i b) ↔
      (K.pullback hi).vanishingOrder (K.pullbackSections hi t) b ≠ ⊤ := by
  refine ⟨fun h ↦ h.vanishingOrder_ne_top hi
    (Eventually.of_forall fun z ↦ (hs.zero_iff _).mpr (mem_range_self z))
    (by filter_upwards [self_mem_nhdsWithin] with z hz; exact he.injective.ne hz),?_⟩
  intro hn
  let A := K.pullback hi
  let u := K.pullbackSections hi t
  have hh := eventually_ne_zero_of_curveOrderAt_ne_top
    (A.mem_sections_iff_at_index.mp u.property b) hn
  have h' : ∀ᶠ z in 𝓝 b, t.val (i z) = 0 → z = b := by
    rw [eventually_nhdsWithin_iff] at hh
    filter_upwards [hh,(A.domain _).isOpen.mem_nhds (A.mem_domain b)] with z hz hz' ht
    by_contra hne
    exact hz hne ((A.coeff_eq_zero_iff u.val hz').mpr ht)
  rw [he.isInducing.nhds_eq_comap,eventually_comap] at h'
  unfold IsolatedCommonZeroAt
  filter_upwards [h'] with y hy hy' ht
  obtain ⟨z,rfl⟩ := (hs.zero_iff y).mp hy'
  exact congrArg i (hy z rfl ht)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))

include hs he e hd in
theorem localIntersection_eq_vanishingOrder
    (h : IsolatedCommonZeroAt s t (i b)) :
    localIntersection s t (i b) =
      ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat := by
  refine (hs.intersectionRestrictionEquiv hi e he hd t).toLinearEquiv.finrank_eq.trans ?_
  exact holomorphicGerms.finrank_quotient_ofFun
    ((K.pullback hi).mem_sections_iff_at_index.mp (K.pullbackSections hi t).property b)
    ((hs.isolatedCommonZeroAt_iff hi he).mp h)

end IsDefiningSection

end LineCocycle

end ComplexGeometry
