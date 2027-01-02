module

import ComplexGeometry.Curve.Divisor.Section.DivisorSections
import ComplexGeometry.Fibration.Tube.Section.TubeGerm
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.Curve.Germ.CurvePole
public import ComplexGeometry.LineBundle.Section.Restriction
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Meromorphic representatives over any open set

The function is specified on the ambient curve. Only its restriction
to the open set matters. At a point of the support the condition is on
the punctured germ, independently of the chosen point value.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B]
  [IsManifold 𝓘(ℂ) ∞ B] (D : Function.locallyFinsupp B ℤ) (U : Opens B)

theorem existsUnique_sectionOn_iff (f : B → ℂ) :
    (∃! s : (line D).sectionsOn U, ∀ x : U, D x.val = 0 → s.val x = f x.val) ↔
      (∀ b ∈ U, D b = 0 → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) ∧
      ∀ b ∈ U, CurveMeromorphicAt f b ∧ -(D b : WithTop ℤ) ≤ curveMeromorphicOrderAt f b := by
  classical
  constructor
  · rintro ⟨s, hs, _⟩
    let F : B → ℂ := Function.extend (Subtype.val : U → B) s.val 0
    have hF (z : U) : F z.val = s.val z := Subtype.val_injective.extend_apply _ _ z
    have hcoeff (b z : B) (hzU : z ∈ U) : (line D).openCoeff s b z = (line D).coeff F b z := by
      rw [(line D).openCoeff_apply s b ⟨z, hzU⟩]
      change (line D).factor ((line D).indexAt z) b z * s.val ⟨z, hzU⟩ =
        (line D).factor ((line D).indexAt z) b z * F z
      rw [hF ⟨z, hzU⟩]
    constructor
    · intro b hb hDb
      have hg := (line D).contMDiffAt_openCoeff s hb (mem_domain D b)
      apply hg.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds hb, (domain D b).isOpen.mem_nhds (mem_domain D b),
        (isOpen_regularSet D).mem_nhds hDb] with z hzU hzD hz0
      have hh := hcoeff b z hzU
      rw [coeff_of_eq_zero D F hzD hDb, hF ⟨z, hzU⟩] at hh
      exact (hs ⟨z, hzU⟩ hz0).symm.trans hh.symm
    · intro b hb
      apply curveMeromorphicAt_pole_iff.mpr
      refine ⟨(line D).openCoeff s b, (line D).contMDiffAt_openCoeff s hb (mem_domain D b), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hb),
        mem_nhdsWithin_of_mem_nhds ((domain D b).isOpen.mem_nhds (mem_domain D b)),
        self_mem_nhdsWithin] with z hzU hzD hne
      have hz0 : D z = 0 := eq_zero_of_mem_domain D hzD hne
      have hh := hcoeff b z hzU
      rw [coeff_of_ne D F hzD hne, hF ⟨z, hzU⟩, hs ⟨z, hzU⟩ hz0] at hh
      simpa only [equation] using hh
  · rintro ⟨hf, hbound⟩
    have hex (b : U) : ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b.val ∧
        (D b.val = 0 → g b.val = f b.val) ∧
        ∀ᶠ z in 𝓝 b.val, z ≠ b.val → g z = equation D b.val z * f z := by
      by_cases hb : D b.val = 0
      · refine ⟨f, hf b.val b.property hb, fun _ ↦ rfl, ?_⟩
        filter_upwards [] with z hz
        simp [equation, hb]
      · obtain ⟨g, hg, he⟩ := curveMeromorphicAt_pole_iff.mp (hbound b.val b.property)
        refine ⟨g, hg, (fun hzero ↦ (hb hzero).elim), ?_⟩
        have hh := eventually_nhdsWithin_iff.mp he
        filter_upwards [hh] with z hz hne
        simpa [equation] using hz hne
    choose G hGa hG0 hGe using hex
    let F : B → ℂ := fun z ↦ if hz : z ∈ U then G ⟨z, hz⟩ z else 0
    have hF (z : U) : F z.val = G z z.val := by simp [F, z.property]
    have hFreg (z : U) (hz : D z.val = 0) : F z.val = f z.val := (hF z).trans (hG0 z hz)
    have hlocal (b : U) : (line D).coeff F b.val =ᶠ[𝓝 b.val] G b := by
      filter_upwards [U.isOpen.mem_nhds b.property,
        (domain D b.val).isOpen.mem_nhds (mem_domain D b.val), hGe b] with z hzU hzD hzG
      by_cases hz : z = b.val
      · subst z
        change factor D b.val b.val b.val * F b.val = G b b.val
        simp [factor, hF b]
      · have hz0 : D z = 0 := eq_zero_of_mem_domain D hzD hz
        rw [coeff_of_ne D F hzD hz, hFreg ⟨z, hzU⟩ hz0]
        exact (hzG hz).symm
    have hsec : F ∘ (Subtype.val : U → B) ∈ (line D).sectionsOn U := by
      apply ((line D).restrict U).mem_sections_iff_at_index.mpr
      intro b
      have hh := (hGa b).congr_of_eventuallyEq (hlocal b)
      exact hh.comp b (contMDiff_subtypeVal (U := U) b)
    let s : (line D).sectionsOn U := ⟨F ∘ Subtype.val, hsec⟩
    refine ⟨s, ?_, ?_⟩
    · intro x hx
      exact hFreg x hx
    · intro t ht
      apply ((line D).restrict U).eq_of_dense
        ((dense_regularSet D).preimage U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap)
      intro x hx
      exact (ht x hx).trans (hFreg x hx).symm

end ComplexGeometry.CurveDivisor
