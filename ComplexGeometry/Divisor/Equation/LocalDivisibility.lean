module

import ComplexGeometry.LineBundle.Section.DenseExtension
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Testing divisibility by local equations

Test in one fixed pair of frames around each point. The holomorphic
factors glue by the density of the nonzero locus of the first section.
The argument works in arbitrary complex dimension.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {ν : Type*} {N : LineCocycle E M ν}
  {s : L.sections} {t : K.sections} {u : N.sections}

/-- A local coefficient factor gives the quotient as a section of the Hom line. -/
theorem exists_local_quotient {x : M} {g : M → ℂ}
    (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g z)
    (he : ∀ᶠ z in 𝓝 x, K.coeff t.val (K.indexAt x) z = g z * L.coeff s.val (L.indexAt x) z) :
    ∃ (U : Opens M) (_ : x ∈ U) (a : (L.homLine K).sectionsOn U),
      ∀ y : U, s.val y.val ≠ 0 → a.val y = t.val y.val / s.val y.val := by
  have hn := inter_mem (inter_mem hg he)
    (inter_mem ((L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x))
      ((K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)))
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hn
  let U : Opens M := ⟨V, hVo⟩
  have hU : U ≤ (L.homLine K).domain (L.indexAt x, K.indexAt x) := by
    intro y hy
    exact (hV hy).2
  let G : HolomorphicFunction E U := ⟨g ∘ Subtype.val, fun y ↦
    ((hV y.property).1.1).comp y contMDiff_subtypeVal.contMDiffAt⟩
  let a := ((L.homLine K).localCoeffEquiv hU).symm G
  refine ⟨U, hxV, a, ?_⟩
  intro y hsy
  have ha := congrFun (congrArg DFunLike.coe (((L.homLine K).localCoeffEquiv hU).apply_symm_apply G)) y
  rw [(L.homLine K).localCoeffEquiv_apply] at ha
  change (L.homLine K).factor ((L.homLine K).indexAt y.val) (L.indexAt x, K.indexAt x) y.val * a.val y = g y.val at ha
  have hh := (hV y.property).1.2
  have hl := L.factor_ne_zero (L.mem_domain y.val) (hV y.property).2.1
  have hk := K.factor_ne_zero (K.mem_domain y.val) (hV y.property).2.2
  change K.coeff t.val (K.indexAt x) y.val = g y.val * L.coeff s.val (L.indexAt x) y.val at hh
  simp only [homLine, tensor, power, coeff, zpow_neg, zpow_one] at ha hh
  field_simp at ha
  have hmul : a.val y * s.val y.val = t.val y.val := by
    apply mul_left_cancel₀ hk
    calc
      _ = (K.factor (K.indexAt y.val) (K.indexAt x) y.val * a.val y) * s.val y.val := by ring
      _ = _ := by rw [ha]; simpa [mul_assoc, mul_comm, mul_left_comm] using hh.symm
  exact (eq_div_iff hsy).mpr hmul

theorem dividesSection_of_local (hs : Dense {x | s.val x ≠ 0})
    (h : ∀ x, ∃ g : M → ℂ,
      (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g z) ∧
      ∀ᶠ z in 𝓝 x, K.coeff t.val (K.indexAt x) z = g z * L.coeff s.val (L.indexAt x) z) :
    DividesSection s t := by
  let f : M → ℂ := fun x ↦ t.val x / s.val x
  have hh : ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (a : (L.homLine K).sectionsOn U),
      ∀ y : U, y.val ∈ {x | s.val x ≠ 0} → a.val y = f y.val := by
    intro x
    obtain ⟨g, hg, he⟩ := h x
    exact exists_local_quotient hg he
  obtain ⟨a, ha, _⟩ := (L.homLine K).existsUnique_section_of_dense_local hs hh
  refine ⟨a, ?_⟩
  apply K.eq_of_dense hs
  intro x hx
  change a.val x * s.val x = t.val x
  rw [ha hx]
  exact div_mul_cancel₀ _ hx

/-- The condition can also be read from a global factor. -/
theorem DividesSection.local_factor (h : DividesSection s t) (x : M) :
    ∃ g : M → ℂ,
      (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g z) ∧
      ∀ᶠ z in 𝓝 x, K.coeff t.val (K.indexAt x) z = g z * L.coeff s.val (L.indexAt x) z := by
  obtain ⟨a, ha⟩ := h
  let i := L.indexAt x
  let j := K.indexAt x
  let g := (L.homLine K).coeff a.val (i, j)
  refine ⟨g, ?_, ?_⟩
  · have hh := ((L.homLine K).mem_sections_iff.mp a.property) (i, j)
    filter_upwards [((L.homLine K).domain (i, j)).isOpen.mem_nhds
      (show x ∈ (L.homLine K).domain (i, j) from ⟨L.mem_domain x, K.mem_domain x⟩)] with z hz
    exact (hh z hz).contMDiffAt (((L.homLine K).domain (i, j)).isOpen.mem_nhds hz)
  · filter_upwards [((L.domain i).isOpen.mem_nhds (L.mem_domain x)),
      ((K.domain j).isOpen.mem_nhds (K.mem_domain x))] with z hzL hzK
    have hh := congrFun (congrArg Subtype.val ha) z
    change a.val z * s.val z = t.val z at hh
    have hl := L.factor_ne_zero (L.mem_domain z) hzL
    simp only [g, homLine_coeff, coeff, div_eq_mul_inv]
    rw [← hh]
    field_simp
    ring

end ComplexGeometry.LineCocycle
