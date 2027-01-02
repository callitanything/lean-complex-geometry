module

import ComplexGeometry.LineBundle.Section.OnSubset.Ratio
import ComplexGeometry.Manifold.Extension.RootRegularity
public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Extending equal values on a fiber of a compact source for a torsion line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E F M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {S : Set M}
  {κ : Type*} {K : LineCocycle E M κ} {w : M → ℂ}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hs : ∀ y, i y ∈ S)
  [IsManifold 𝓘(ℂ,F) ∞ B] [CompactSpace B]
  {m : ℕ} (hm : 0 < m) (hw : (K.power m).IsSectionAlong S w)
  (hn : ∀ x ∈ S, w x ≠ 0) (t : (K.pullback hi).sections)

include hs hw hn

theorem power_coeff_on_fiber {x : M} {z : ℂ} (hx : x ∈ S)
    (ht : ∀ b, i b = x → t.val b = z) :
    ∃ g : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = z ^ m ∧
      (z = 0 → 0 < m → ∀ y, g y = 0) ∧ ∀ b, i b = x →
      ∀ᶠ y in 𝓝 b, ((K.pullback hi).coeff t.val (K.indexAt x) y) ^ m = g (i y) := by
  let a : ((K.power m).pullback hi).sections := (K.pullback hi).powSection t m
  have hl : IsLocallyConstant (fun b ↦ t.val b ^ m / w (i b)) :=
    hw.locallyConstant_ratio hi hs hn a
  obtain ⟨G,hG,he⟩ := hw x hx
  have hx' : G x = w x := (he.self_of_nhds hx).symm.trans ((K.power m).coeff_indexAt w x)
  refine ⟨fun u ↦ z ^ m / w x * G u,contMDiffAt_const.mul hG,?_,?_,?_⟩
  · exact (congrArg (z ^ m / w x * ·) hx').trans (div_mul_cancel₀ _ (hn x hx))
  · rintro rfl hm y
    simp only [zero_pow hm.ne',zero_div,zero_mul]
  · intro b hb
    filter_upwards [hl.eventually_eq b,(hi b).continuousAt.eventually (hb.symm ▸ he)]
      with y hy hy'
    change t.val y ^ m / w (i y) = t.val b ^ m / w (i b) at hy
    rw [ht b hb,hb] at hy
    rw [hb] at hy'
    rw [← hy,← hy' (hs y)]
    simp only [coeff,pullback,power,zpow_natCast,mul_pow,Function.comp_apply]
    have h := hn _ (hs y)
    field_simp

include hm in
theorem extend_equal_coeff_on_fiber {x : M} {z : ℂ} (hx : x ∈ S)
    (ht : ∀ b, i b = x → t.val b = z) :
    ∃ g : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ ∀ b, i b = x →
      (K.pullback hi).coeff t.val (K.indexAt x) =ᶠ[𝓝 b] g ∘ i := by
  obtain ⟨g,hg,hgx,h0,he⟩ := power_coeff_on_fiber hi hs hw hn t hx ht
  by_cases hz : z = 0
  · refine ⟨fun _ ↦ 0,contMDiffAt_const,fun b hb ↦ ?_⟩
    filter_upwards [he b hb] with y hy
    exact of_not_not fun h ↦ pow_ne_zero m h (hy.trans (h0 hz hm _))
  have hp := isLocalDiffeomorphAt_pow hz hm
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ hp.localInverse (g x) := by
    rw [hgx]
    exact hp.contMDiffAt_localInverse
  refine ⟨hp.localInverse ∘ g,hd.comp x hg,fun b hb ↦ ?_⟩
  let u := (K.pullback hi).coeff t.val (K.indexAt x)
  have hu : ContinuousAt u b := by
    subst x
    exact ((K.pullback hi).mem_sections_iff_at_index.mp t.property b).continuousAt
  have hb' : u b = z := by
    subst x
    exact ((K.pullback hi).coeff_indexAt t.val b).trans (ht b rfl)
  have hv : u b ∈ hp.localInverse.target := hb'.symm ▸ hp.localInverse_mem_target
  filter_upwards [he b hb,hu.preimage_mem_nhds (hp.localInverse.open_target.mem_nhds hv)] with y hy hy'
  simp only [Function.comp_apply,← hy]
  exact (hp.localInverse_left_inv hy').symm

end LineCocycle

end ComplexGeometry
