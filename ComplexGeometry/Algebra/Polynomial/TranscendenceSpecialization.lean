module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Specialization at a zero in transcendence degree at most one
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Algebra Polynomial

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  {s t : A}

/-- Eliminate a nonzero element from two generators. The multiplier belongs
to their algebra, so it stays regular wherever both generators are regular. -/
theorem exists_polynomial_multiple_of_trdeg_le_one (h : trdeg K A ≤ 1) (hs : s ≠ 0) (t : A) :
    ∃ p : K[X], p ≠ 0 ∧ ∃ u ∈ adjoin K ({s, t} : Set A), s * u = aeval t p := by
  by_cases ht : IsAlgebraic K t
  · obtain ⟨p, hp, he⟩ := ht
    exact ⟨p, hp, 0, zero_mem _, by rw [mul_zero, he]⟩
  have hi : AlgebraicIndependent K (fun _ : Unit ↦ t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)
  let R := adjoin K (Set.range fun _ : Unit ↦ t)
  have ha : Algebra.IsAlgebraic R A := hb.isAlgebraic
  obtain ⟨u, hu, r, hr, he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) s).exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_iff_ne_zero.mpr hs)
  have hsub : R ≤ adjoin K ({s, t} : Set A) :=
    Algebra.adjoin_mono (by rw [Set.range_const]; simp)
  obtain ⟨r, hr'⟩ := r
  rw [show R = adjoin K {t} by unfold R; rw [Set.range_const],
    adjoin_singleton_eq_range_aeval] at hr'
  obtain ⟨p, hp⟩ := hr'
  refine ⟨p, ?_, u, ?_, he.trans hp.symm⟩
  · intro hz
    exact hr (Subtype.ext (hp.symm.trans (by rw [hz, map_zero]; rfl)))
  · clear he
    induction hu using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact subset_adjoin (by simp)
    | algebraMap a => exact hsub a.property
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

end ComplexGeometry
