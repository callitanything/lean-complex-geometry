module

import ComplexGeometry.Curve.Divisor.Section.DivisorSectionsOn
public import ComplexGeometry.Curve.Divisor.WeilComparison
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Normalize
import TauCeti.Geometry.Manifold.ChartedSpace
public import ComplexGeometry.Curve.Germ.CurvePole
import ComplexGeometry.Curve.Divisor.Section.DivisorSections
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Comparing normalized meromorphic functions with cocycle sections

The two descriptions are compared away from the support of the divisor.
There is no pointwise equality constraint on the support, where the
normalized values and the local coefficients use different conventions.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] (D : Function.locallyFinsupp B ℤ) (U : Opens B)

theorem existsUnique_cocycle_of_divisorSection (f : divisorSections (toWeil D) U) :
    ∃! s : (line D).sectionsOn U, ∀ x : U, D x.val = 0 → s.val x = f.val x := by
  classical
  let F : B → ℂ := Function.extend (Subtype.val : U → B) f.val 0
  have hF (x : U) : F x.val = f.val x := Subtype.val_injective.extend_apply _ _ x
  have hsec : ∃! s : (line D).sectionsOn U, ∀ x : U, D x.val = 0 → s.val x = F x.val := by
    apply (existsUnique_sectionOn_iff D U F).mpr
    constructor
    · intro b hb hz
      have hh := isDivisorSectionAt_extend f.property (⟨b, hb⟩ : U)
      exact (hh.contMDiffAt (by simpa only [toWeil_apply, hz] using (le_refl (0 : ℤ)))).of_le (by simp)
    · intro b hb
      have hh := isDivisorSectionAt_extend f.property (⟨b, hb⟩ : U)
      constructor
      · simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def] using hh.meromorphicAt
      · simpa [curveMeromorphicOrderAt, TauCeti.RiemannSurface.meromorphicOrderAt_def,
          toWeil_apply] using hh.neg_le_meromorphicOrderAt
  obtain ⟨s, hs, hu⟩ := hsec
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    exact (hs x hx).trans (hF x)
  · intro t ht
    apply hu t
    intro x hx
    exact (ht x hx).trans (hF x).symm

theorem existsUnique_divisorSection_of_cocycle (s : (line D).sectionsOn U) :
    ∃! f : divisorSections (toWeil D) U, ∀ x : U, D x.val = 0 → f.val x = s.val x := by
  classical
  let F : B → ℂ := Function.extend (Subtype.val : U → B) s.val 0
  have hF (x : U) : F x.val = s.val x := Subtype.val_injective.extend_apply _ _ x
  have huniq : ∃! t : (line D).sectionsOn U, ∀ x : U, D x.val = 0 → t.val x = F x.val := by
    refine ⟨s, ?_, ?_⟩
    · intro x hx
      exact (hF x).symm
    · intro t ht
      apply ((line D).restrict U).eq_of_dense
        ((dense_regularSet D).preimage U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap)
      intro x hx
      exact (ht x hx).trans (hF x)
  obtain ⟨hf, hm⟩ := (existsUnique_sectionOn_iff D U F).mp huniq
  let G : B → ℂ := toDivisorSection (toWeil D) F
  have hG : ∀ x ∈ U, IsDivisorSectionAt (toWeil D) G x := by
    intro x hx
    have hmer : TauCeti.RiemannSurface.MeromorphicAt F x := by
      simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def] using (hm x hx).1
    apply isDivisorSectionAt_toDivisorSection hmer
    simpa [curveMeromorphicOrderAt, TauCeti.RiemannSurface.meromorphicOrderAt_def,
      toWeil_apply] using (hm x hx).2
  let f : divisorSections (toWeil D) U := ⟨G ∘ Subtype.val, comp_val_mem_divisorSections hG⟩
  have hreg (x : U) (hx : D x.val = 0) : f.val x = s.val x := by
    have hcontG : ContinuousAt G x.val := (hG x.val x.property).contMDiffAt (by simp [hx]) |>.continuousAt
    have hcontF : ContinuousAt F x.val := (hf x.val x.property hx).continuousAt
    have hmer : TauCeti.RiemannSurface.MeromorphicAt F x.val := by
      simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def] using (hm x.val x.property).1
    have he := toDivisorSection_eventuallyEq (toWeil D) hmer
    have : (𝓝[≠] x.val).NeBot := (TauCeti.tendsto_chartAt_symm_nhdsNE (H := ℂ) x.val).neBot
    have hv := tendsto_nhds_unique_of_eventuallyEq
      (hcontG.tendsto.mono_left nhdsWithin_le_nhds)
      (hcontF.tendsto.mono_left nhdsWithin_le_nhds) he
    exact hv.trans (hF x)
  refine ⟨f, hreg, ?_⟩
  intro t ht
  apply divisorSections_ext_nhdsNE
  intro x
  have hlocal := eventually_nhdsWithin_iff.mp ((toWeil D).eventually_eq_zero_nhdsNE x.val)
  have hnear := continuous_subtypeVal.continuousAt.eventually hlocal
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
  have hval : y.val ≠ x.val := fun he ↦ hne (Subtype.ext he)
  have hz : D y.val = 0 := by simpa only [toWeil_apply] using hy hval
  exact (ht y hz).trans (hreg y hz).symm

end ComplexGeometry.CurveDivisor
