module

public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.LineBundle.Section.Power.Root
public import ComplexGeometry.Curve.Divisor.ZeroDivisorComparison
public import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# Roots of sections on a curve

For a nonzero section of a holomorphic line the obstruction is exactly
the list of multiplicities of its zeros. Taking the divisor line of the
quotient constructs a matching root section and an isomorphism.
-/

public section

open Function
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T1Space B] [ConnectedSpace B]
  {L : LineCocycle ℂ B ι} {s : L.sections} {n : ℕ}

theorem exists_iso_zeroDivisor (hs : s ≠ 0) :
    ∃ e : (CurveDivisor.line (L.zeroDivisor s hs)).Iso L,
      e.sectionsEquiv (CurveDivisor.canonicalSection _ (L.zeroDivisor_nonneg hs)) = s := by
  have hzero := CurveDivisor.canonicalSection_ne_zero (L.zeroDivisor s hs) (L.zeroDivisor_nonneg hs)
  apply (zeroDivisor_eq_iff_iso hzero hs).mp
  exact CurveDivisor.zeroDivisor_canonicalSection _ _

theorem hasSectionRoot_iff_zeroDivisor (hs : s ≠ 0) (hn : 0 < n) :
    L.HasSectionRoot s n ↔ ∃ D : locallyFinsupp B ℤ, 0 ≤ D ∧ L.zeroDivisor s hs = n • D := by
  constructor
  · rintro ⟨R, a, e, he⟩
    have ha : a ≠ 0 := by
      intro hz
      have hp : R.powSection a n = 0 := by
        apply Subtype.ext
        funext x
        simp [powSection_apply, hz, hn.ne']
      apply hs
      rw [← he, hp, map_zero]
    refine ⟨R.zeroDivisor a ha, R.zeroDivisor_nonneg ha, ?_⟩
    have hh := e.zeroDivisor_eq (powSection_ne_zero ha n)
    have hh' : L.zeroDivisor s hs = (R.power n).zeroDivisor (R.powSection a n) (powSection_ne_zero ha n) := by
      simpa only [he] using hh
    exact hh'.trans (zeroDivisor_powSection ha n)
  · rintro ⟨D, hD, hdiv⟩
    let R := CurveDivisor.line D
    let a := CurveDivisor.canonicalSection D hD
    have ha : a ≠ 0 := CurveDivisor.canonicalSection_ne_zero D hD
    have hp := powSection_ne_zero ha n
    have heq : (R.power n).zeroDivisor (R.powSection a n) hp = L.zeroDivisor s hs := by
      rw [zeroDivisor_powSection ha n, CurveDivisor.zeroDivisor_canonicalSection]
      exact hdiv.symm
    obtain ⟨e, he⟩ := (zeroDivisor_eq_iff_iso hp hs).mp heq
    exact ⟨R, a, e, he⟩

theorem hasSectionRoot_iff_dvd (hs : s ≠ 0) (hn : 0 < n) :
    L.HasSectionRoot s n ↔ ∀ b, (n : ℤ) ∣ L.zeroDivisor s hs b := by
  rw [hasSectionRoot_iff_zeroDivisor hs hn]
  constructor
  · rintro ⟨D, hD, h⟩ b
    rw [h]
    exact ⟨D b, by simp⟩
  · intro h
    let D := (L.zeroDivisor s hs).mapRange (fun k : ℤ ↦ k / (n : ℤ)) (by simp)
    refine ⟨D, ?_, ?_⟩
    · intro b
      change 0 ≤ L.zeroDivisor s hs b / (n : ℤ)
      exact Int.ediv_nonneg (L.zeroDivisor_nonneg hs b) (by exact_mod_cast hn.le)
    · ext b
      change L.zeroDivisor s hs b = (n : ℤ) * (L.zeroDivisor s hs b / (n : ℤ))
      exact (Int.ediv_mul_cancel (h b)).symm.trans (mul_comm _ _)

end ComplexGeometry.LineCocycle
