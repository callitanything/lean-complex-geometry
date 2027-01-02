module

import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves

/-!
# Negative powers with a section and the top cohomology comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}
variable {d : finrank ℂ E = 2} {μ : Type*} {A : LineCocycle E M μ}
  {u : A.sections}

omit [ConnectedSpace M] [CompactSpace M] [T2Space M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem isTorsion_of_isTrivial_negative_power {e : ℤ} (he : e < 0)
    (h : (L.power e).IsTrivial) : L.IsTorsion := by
  have hd := (L.isTrivial_power_iff e).mp h
  refine ⟨(-e).toNat, by omega, ?_⟩
  rw [isTrivial_power_iff, Int.toNat_of_nonneg (by omega : 0 ≤ -e)]
  exact dvd_neg.mpr hd

/-- Failure of the expected vanishing on a non-torsion line gives a
specific failure of the dimension bound dual to the top cohomology. -/
theorem IsNefOnCurves.exists_excess_of_negative_power (h : L.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2) (hn : ¬ L.IsTorsion) {e : ℤ} (he : e < 0)
    (hb : 0 < finrank ℂ (L.power e).sections) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have := nontrivial_of_finrank_pos hb
  obtain ⟨v,hv⟩ := exists_ne (0 : (L.power e).sections)
  by_cases hx : ∃ x, v.val x = 0
  · obtain ⟨x,hx⟩ := hx
    exact h.exists_excess_of_negative_power_zero ha he hv hx
  exact (hn (isTorsion_of_isTrivial_negative_power he ⟨v,not_exists.mp hx⟩)).elim

theorem IsNefOnCurves.negative_powers_or_second_excess (h : L.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2) (hn : ¬ L.IsTorsion) :
    (∀ e : ℤ, e < 0 → finrank ℂ (L.power e).sections = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hb : ∃ e : ℤ, e < 0 ∧ 0 < finrank ℂ (L.power e).sections
  · obtain ⟨e,he,hb⟩ := hb
    exact Or.inr (h.exists_excess_of_negative_power ha hn he hb)
  exact Or.inl (fun e he ↦ Nat.eq_zero_of_not_pos fun hp ↦ hb ⟨e,he,hp⟩)

end ComplexGeometry.LineCocycle
