module

public import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrame
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Curve.Germ.CurveFactor
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Curve.Germ.CurveMeromorphicOrder

/-!
# Recovering the line from the orders of a meromorphic section

Over each preferred chart divide by the signed power of the parameter.
The resulting units determine a unique isomorphism from the divisor
line by agreement of punctured germs.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] {D : Function.locallyFinsupp B ℤ} {L : LineCocycle ℂ B ι} {s : B → ℂ}

theorem HasMeromorphicDivisor.existsUnique_iso (h : L.HasMeromorphicDivisor s D) :
    ∃! e : (line D).Iso L, ∀ b, e.hom.val =ᶠ[𝓝[≠] b] s := by
  classical
  choose u hu hune he using fun b ↦ (curveMeromorphicOrderAt_eq_iff (f := L.coeff s (L.indexAt b))
    (b := b) (d := D b)).mp (h b)
  let a : B → ℂ := fun b ↦ u b b
  have hnear (b : B) : ∀ᶠ y in 𝓝 b, y ≠ b →
      L.coeff s (L.indexAt b) y = equation D b y * u b y := by
    have hh := eventually_nhdsWithin_iff.mp (he b)
    filter_upwards [hh] with y hy hne
    simpa [equation] using hy (by simpa using hne)
  have hassoc (b : B) : a =ᶠ[𝓝[≠] b] s := by
    have hh := (hnear b).eventually_nhds
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds ((CurveDivisor.domain D b).isOpen.mem_nhds (CurveDivisor.mem_domain D b)),
      mem_nhdsWithin_of_mem_nhds ((L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)),
      (eventually_contMDiffAt_curve (hu b)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hyD hyL hyu hyne
    have hyb : y ≠ b := by simpa using hyne
    have hDy : D y = 0 := CurveDivisor.eq_zero_of_mem_domain D hyD hyb
    let v : B → ℂ := fun z ↦ L.factor (L.indexAt b) (L.indexAt y) z * (equation D b z * u b z)
    have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v y := by
      have hfac := (L.regular (L.indexAt b) (L.indexAt y) y ⟨hyL, L.mem_domain y⟩).contMDiffAt
        (((L.domain (L.indexAt b)).isOpen.inter (L.domain (L.indexAt y)).isOpen).mem_nhds ⟨hyL, L.mem_domain y⟩)
      have heq := contMDiffAt_equation D hyD (CurveDivisor.mem_domain D y) (Ne.symm hyb)
      exact hfac.mul (heq.mul hyu)
    have hvEq : L.coeff s (L.indexAt y) =ᶠ[𝓝 y] v := by
      filter_upwards [hy, (L.domain (L.indexAt b)).isOpen.mem_nhds hyL,
        (L.domain (L.indexAt y)).isOpen.mem_nhds (L.mem_domain y),
        isOpen_compl_singleton.mem_nhds hyb] with z hz hzb hzy hne
      rw [L.coeff_change s hzb hzy, hz hne]
    have hvy : v y = s y := by
      have hval := hvEq.self_of_nhds
      simpa only [L.coeff_indexAt] using hval.symm
    have hpunct : L.coeff s (L.indexAt y) =ᶠ[𝓝[≠] y] u y := by
      filter_upwards [he y] with z hz
      simpa [hDy] using hz
    have hvg : v =ᶠ[𝓝[≠] y] u y := (hvEq.filter_mono nhdsWithin_le_nhds).symm.trans hpunct
    let : (𝓝[≠] y).NeBot := nhdsNE_neBot_curve y
    have heq := tendsto_nhds_unique_of_eventuallyEq
      (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hu y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hvg
    exact heq.symm.trans hvy
  have ha : a ∈ ((line D).homLine L).sections := by
    apply ((line D).mem_hom_iff_at_index L).mpr
    intro b
    have hreg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (u b) b := hu b
    apply hreg.congr_of_eventuallyEq
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hassoc b, he b,
        mem_nhdsWithin_of_mem_nhds ((CurveDivisor.domain D b).isOpen.mem_nhds (CurveDivisor.mem_domain D b)),
        self_mem_nhdsWithin] with y hay hey hyD hyne
      have hyb : y ≠ b := by simpa using hyne
      have hDy : D y = 0 := CurveDivisor.eq_zero_of_mem_domain D hyD hyb
      change L.coeff a (L.indexAt b) y / CurveDivisor.factor D y b y = u b y
      have hcoeff : L.coeff a (L.indexAt b) y = L.coeff s (L.indexAt b) y := by simp only [coeff, hay]
      have hfac : CurveDivisor.factor D y b y = equation D b y := by
        simp [CurveDivisor.factor, hyb, equation, hDy]
      rw [hcoeff, hfac]
      have hne : equation D b y ≠ 0 := equation_ne_zero D hyD (CurveDivisor.mem_domain D y) (Ne.symm hyb)
      have he' : L.coeff s (L.indexAt b) y = equation D b y * u b y := by
        simpa [equation] using hey
      rw [he', mul_div_cancel_left₀ _ hne]
    · change L.coeff a (L.indexAt b) b / CurveDivisor.factor D b b b = u b b
      simp [CurveDivisor.factor, a]
  let e : (line D).Iso L := ⟨⟨a, ha⟩, hune⟩
  refine ⟨e, hassoc, ?_⟩
  intro e' he'
  apply Iso.ext
  apply Subtype.ext
  funext b
  let H := (line D).homLine L
  let : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have hcont' := (H.mem_sections_iff_at_index.mp e'.hom.property b).continuousAt
  have hcont := (H.mem_sections_iff_at_index.mp e.hom.property b).continuousAt
  have hEq : H.coeff e'.hom.val (H.indexAt b) =ᶠ[𝓝[≠] b]
      H.coeff e.hom.val (H.indexAt b) := by
    filter_upwards [he' b, hassoc b] with y hy hy'
    change H.factor (H.indexAt y) (H.indexAt b) y * e'.hom.val y =
      H.factor (H.indexAt y) (H.indexAt b) y * a y
    rw [hy, hy']
  have hval := tendsto_nhds_unique_of_eventuallyEq
    (hcont'.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) hEq
  simpa only [coeff_indexAt] using hval

theorem hasMeromorphicDivisor_iff_picardClass :
    (∃ f, L.HasMeromorphicDivisor f D) ↔ (line D).picardClass = L.picardClass := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, _, _⟩ := hf.existsUnique_iso
    exact e.picardClass_eq
  · intro h
    obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp h
    exact ⟨e.hom.val, e.hasMeromorphicDivisor⟩

end ComplexGeometry.LineCocycle
