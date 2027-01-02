module

import ComplexGeometry.Surface.Inoue.Map.Biholomorphism
public import ComplexGeometry.Surface.Inoue.Map.Maps

/-!
# Diagonal multipliers of nonconstant maps of Inoue surfaces
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

open UpperAffine

namespace UpperAffine.MapsGroup

variable {d e : UpperExtension} {A : UpperAffine} (h : A.MapsGroup d.group e.group)

include h

/-- Conjugation takes the positive generator of the dilation quotient
to a positive power. Both diagonal multipliers have the same exponent. -/
theorem exists_power : ∃ n : ℕ, 0 < n ∧
    d.step.a = e.step.a ^ n ∧ d.step.r = e.step.r ^ n := by
  obtain ⟨l, hl, n, he⟩ := e.normal_form _ (h _ d.step_mem)
  have ha := congrArg UpperAffine.a he
  rw [mul_a, mul_a, inv_a, mul_comm A.a d.step.a, mul_assoc, mul_inv_cancel₀ A.pos.ne',
    mul_one, mul_a, (e.diagonal_eq hl).1, one_mul, UpperExtension.zpow_a] at ha
  have hn : 0 < n := (zpow_right_strictMono₀ e.expands).lt_iff_lt.mp (by
    rw [zpow_zero, ← ha]
    exact d.expands)
  lift n to ℕ using hn.le
  rw [zpow_natCast] at he ha
  refine ⟨n, by exact_mod_cast hn, ha, ?_⟩
  have hr := congrArg UpperAffine.r he
  rwa [mul_r, mul_r, inv_r, mul_comm A.r d.step.r, mul_assoc, mul_inv_cancel₀ A.unit,
    mul_one, mul_r, (e.diagonal_eq hl).2, one_mul, pow_r] at hr

theorem step_le : e.step.a ≤ d.step.a := by
  obtain ⟨n, hn, ha, _⟩ := h.exists_power
  rw [ha]
  exact le_self_pow₀ e.expands.le hn.ne'

theorem step_eq {B : UpperAffine} (hb : B.MapsGroup e.group d.group) :
    d.step.a = e.step.a ∧ d.step.r = e.step.r := by
  have he := le_antisymm hb.step_le h.step_le
  obtain ⟨n, _, ha, hr⟩ := h.exists_power
  have hn : n = 1 := (pow_right_strictMono₀ e.expands).injective
    (ha.symm.trans (he.trans (pow_one _).symm))
  exact ⟨he, by rwa [hn, pow_one] at hr⟩

end UpperAffine.MapsGroup

theorem InoueMatrix.presentation (d : InoueMatrix) :
    InouePresentation (ℂ × ℂ) d.data.extension.group d.data.proj :=
  ⟨by rw [d.group_eq]; exact .translation d, d.data.quotient,
    isLocalDiffeomorph_orbitProjection d.data.extension.group⟩

theorem InoueNMatrix.presentation (d : InoueNMatrix) :
    InouePresentation (ℂ × ℂ) d.extension.group d.proj :=
  ⟨by rw [d.group_eq]; exact .shear d, d.extension.quotient,
    isLocalDiffeomorph_orbitProjection d.extension.group⟩

namespace InouePresentation

variable {X Y E D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace E X] [ChartedSpace D Y] {d e : UpperExtension}
  {p : InouePlane → X} {q : InouePlane → Y} [CompactSpace X]
  (hp : InouePresentation E d.group p) (hq : InouePresentation D e.group q)

include hp hq

theorem exists_power {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f) (hn : ¬ ∃ y, ∀ x, f x = y) :
    ∃ n : ℕ, 0 < n ∧ d.step.a = e.step.a ^ n ∧ d.step.r = e.step.r ^ n := by
  obtain ⟨_, ha⟩ := (hp.exists_nonconstant_iff hq).mp ⟨f, hf, hn⟩
  exact ha.exists_power

theorem step_eq (f : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, D)⟯ Y) :
    d.step.a = e.step.a ∧ d.step.r = e.step.r := by
  obtain ⟨_, ha, hi⟩ := (hp.biholomorphic_iff hq).mp ⟨f⟩
  exact ha.step_eq hi

end InouePresentation

end ComplexGeometry
