module

import ComplexGeometry.LineBundle.Morphism.Generated
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Recovering an isomorphism from two generating sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type*} {ι μ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {H : LineCocycle E M μ}

/-- Two pairs without simultaneous zeros and with equal cross products
determine a unique identification of the lines carrying both generators. -/
theorem existsUnique_iso_of_two_generators (s t : L.sections) (u v : H.sections)
    (hs : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0)
    (hu : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (hc : ∀ x, s.val x * v.val x = t.val x * u.val x) :
    ∃! e : L.Iso H, e.sectionsEquiv s = u ∧ e.sectionsEquiv t = v := by
  have he (x : M) : ∃ c : ℂ, c * s.val x = u.val x ∧ c * t.val x = v.val x := by
    rcases hs x with h | h
    · refine ⟨u.val x / s.val x,div_mul_cancel₀ _ h,?_⟩
      rw [div_mul_eq_mul_div,div_eq_iff h,mul_comm,← hc x,mul_comm]
    refine ⟨v.val x / t.val x,?_,div_mul_cancel₀ _ h⟩
    rw [div_mul_eq_mul_div,div_eq_iff h,mul_comm,hc x,mul_comm]
  choose a ha hb using he
  have hm : a ∈ (L.homLine H).sections := by
    apply mem_hom_of_generating_sections
    intro x
    rcases hs x with h | h
    · exact ⟨s,u,h,ha⟩
    exact ⟨t,v,h,hb⟩
  have hn (x : M) : a x ≠ 0 := by
    intro hz
    rcases hu x with h | h
    · exact h ((ha x).symm.trans (by rw [hz,zero_mul]))
    exact h ((hb x).symm.trans (by rw [hz,zero_mul]))
  refine ⟨⟨⟨a,hm⟩,hn⟩,⟨Subtype.ext (funext ha),Subtype.ext (funext hb)⟩,?_⟩
  rintro e ⟨hu,hv⟩
  apply Iso.ext
  apply Subtype.ext
  funext x
  change e.hom.val x = a x
  rcases hs x with h | h
  · exact mul_right_cancel₀ h ((congrFun (congrArg Subtype.val hu) x).trans (ha x).symm)
  exact mul_right_cancel₀ h ((congrFun (congrArg Subtype.val hv) x).trans (hb x).symm)

end ComplexGeometry.LineCocycle
