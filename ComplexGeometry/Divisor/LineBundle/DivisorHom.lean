module

public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
public import ComplexGeometry.LineBundle.Morphism.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Maps from a divisor line to a holomorphic line

The signed order of the target coefficient must be at least the
coefficient of the source divisor. The values at points of its support
are recovered by holomorphic extension in the Hom line.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open LineCocycle

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B]
  [IsManifold 𝓘(ℂ) ∞ B] (D : Function.locallyFinsupp B ℤ) (L : LineCocycle ℂ B ι)

theorem existsUnique_hom_iff (f : B → ℂ) :
    (∃! s : (line D).Hom L, EqOn s.val f (regularSet D)) ↔
      (∀ b, D b = 0 → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.coeff f (L.indexAt b)) b) ∧
      ∀ b, CurveMeromorphicAt (L.coeff f (L.indexAt b)) b ∧
        (D b : WithTop ℤ) ≤ curveMeromorphicOrderAt (L.coeff f (L.indexAt b)) b := by
  classical
  let H := (line D).homLine L
  constructor
  · rintro ⟨s, hs, _⟩
    have hlocal (b : B) : ∀ᶠ y in 𝓝[≠] b,
        H.coeff s.val (H.indexAt b) y =
          curveParameter b y ^ (-D b) * L.coeff f (L.indexAt b) y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((CurveDivisor.domain D b).isOpen.mem_nhds
        (CurveDivisor.mem_domain D b)), self_mem_nhdsWithin] with y hyD hyne
      have hyb : y ≠ b := by simpa using hyne
      have hy0 : D y = 0 := CurveDivisor.eq_zero_of_mem_domain D hyD hyb
      change ((line D).homLine L).coeff s.val (b, L.indexAt b) y = _
      rw [(line D).homLine_coeff]
      change L.coeff s.val (L.indexAt b) y / CurveDivisor.factor D y b y = _
      have hcf : L.coeff s.val (L.indexAt b) y = L.coeff f (L.indexAt b) y := by
        simp only [LineCocycle.coeff, hs hy0]
      have hfac : CurveDivisor.factor D y b y = curveParameter b y ^ D b := by
        simp [CurveDivisor.factor, equation, hyb, hy0]
      rw [hcf, hfac]
      simp [zpow_neg, div_eq_mul_inv, mul_comm]
    constructor
    · intro b hb
      have hg := (H.mem_sections_iff_at_index.mp s.property b)
      apply hg.congr_of_eventuallyEq
      apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      · filter_upwards [hlocal b] with y hy
        simpa [hb] using hy.symm
      · have hs0 := hs (show b ∈ regularSet D from hb)
        simpa only [coeff_indexAt] using hs0.symm
    · intro b
      have hg := H.mem_sections_iff_at_index.mp s.property b
      have hh := (curveMeromorphicAt_pole_iff (f := L.coeff f (L.indexAt b))
        (b := b) (d := -D b)).mpr ⟨H.coeff s.val (H.indexAt b), hg, hlocal b⟩
      simpa using hh
  · rintro ⟨hf, hbound⟩
    have hex (b : B) : ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
        (D b = 0 → g b = f b) ∧
        ∀ᶠ y in 𝓝[≠] b,
          g y = curveParameter b y ^ (-D b) * L.coeff f (L.indexAt b) y := by
      by_cases hb : D b = 0
      · refine ⟨L.coeff f (L.indexAt b), hf b hb, ?_, ?_⟩
        · intro _
          simp
        · filter_upwards [] with y
          simp [hb]
      · have hh : CurveMeromorphicAt (L.coeff f (L.indexAt b)) b ∧
            -((-D b : ℤ) : WithTop ℤ) ≤ curveMeromorphicOrderAt (L.coeff f (L.indexAt b)) b := by
          simpa using hbound b
        obtain ⟨g, hg, he⟩ := (curveMeromorphicAt_pole_iff (d := -D b)).mp hh
        exact ⟨g, hg, (fun hzero ↦ (hb hzero).elim), he⟩
    choose G hGa hG0 hGe using hex
    let a : B → ℂ := fun b ↦ G b b
    have ha0 (b : B) (hb : D b = 0) : a b = f b := hG0 b hb
    have hcoeff (b : B) : H.coeff a (H.indexAt b) =ᶠ[𝓝 b] G b := by
      apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      · filter_upwards [hGe b, mem_nhdsWithin_of_mem_nhds
          ((CurveDivisor.domain D b).isOpen.mem_nhds (CurveDivisor.mem_domain D b)),
          self_mem_nhdsWithin] with y hy hyD hyne
        have hyb : y ≠ b := by simpa using hyne
        have hy0 : D y = 0 := CurveDivisor.eq_zero_of_mem_domain D hyD hyb
        change ((line D).homLine L).coeff a (b, L.indexAt b) y = G b y
        rw [(line D).homLine_coeff]
        change L.coeff a (L.indexAt b) y / CurveDivisor.factor D y b y = G b y
        have hcf : L.coeff a (L.indexAt b) y = L.coeff f (L.indexAt b) y := by
          simp only [LineCocycle.coeff, ha0 y hy0]
        have hfac : CurveDivisor.factor D y b y = curveParameter b y ^ D b := by
          simp [CurveDivisor.factor, equation, hyb, hy0]
        rw [hcf, hfac, hy]
        simp [zpow_neg, div_eq_mul_inv, mul_comm]
      · simpa only [a] using H.coeff_indexAt a b
    have ha : a ∈ H.sections := by
      apply H.mem_sections_iff_at_index.mpr
      intro b
      exact (hGa b).congr_of_eventuallyEq (hcoeff b)
    let s : (line D).Hom L := ⟨a, ha⟩
    refine ⟨s, ?_, ?_⟩
    · intro b hb
      exact ha0 b hb
    · intro t ht
      apply H.eq_of_dense (dense_regularSet D)
      intro b hb
      exact (ht hb).trans (ha0 b hb).symm

end ComplexGeometry.CurveDivisor
