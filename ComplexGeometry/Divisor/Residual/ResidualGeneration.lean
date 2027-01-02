module

import ComplexGeometry.LineBundle.Section.ScalarCancellation
public import ComplexGeometry.Divisor.Residual.ResidualSection
public import ComplexGeometry.Curve.Chart.SingleParameter
import ComplexGeometry.Curve.Germ.CurveFactor

/-!
# A residual section generates after descent

First clear poles by the given bound. Then remove one whole copy of the
fiber at a time by division by a simple parameter on the base.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}

variable {hp} in
theorem IsResidual.exists_smul_of_pow_smul {n : ℕ} {g : HolomorphicFunction ℂ B}
    (h : IsResidual (holomorphicPullback hp t) u) (ht : IsSingleParameter t b)
    (hd : Dense {x | t (p x) ≠ 0})
    (he : (holomorphicPullback hp t ^ n) • v = holomorphicPullback hp g • u) :
    ∃ f : HolomorphicFunction ℂ B, v = holomorphicPullback hp f • u := by
  induction n generalizing v g with
  | zero =>
      refine ⟨g, ?_⟩
      simpa using he
  | succ n ih =>
      have he' : holomorphicPullback hp t •
          ((holomorphicPullback hp t ^ n) • v) = holomorphicPullback hp g • u := by
        simpa [pow_succ, mul_smul, mul_comm] using he
      have hgb : g b = 0 := by
        by_contra hg
        apply h.maximal
        apply scalarSection_divides_of_smul_eq hd ?_ he'
        intro x hx
        change t (p x) = 0 at hx
        change g (p x) ≠ 0
        rw [ht.unique (p x) hx]
        exact hg
      obtain ⟨f, hf⟩ := (dvd_of_simple_zero_curve t g ht.unique ht.simple).mpr hgb
      have he'' : (holomorphicPullback hp t ^ n) • v = holomorphicPullback hp f • u := by
        apply smul_injective_of_dense (T := holomorphicPullback hp t) hd
        simpa [hf, map_mul, mul_smul] using he'
      exact ih he''

theorem bijective_smul_pullback_of_residual (hb : Bijective (holomorphicPullback hp))
    (ht : IsSingleParameter t b) (hd : Dense {x | t (p x) ≠ 0})
    (h : IsResidual (holomorphicPullback hp t) u) :
    Bijective (fun f : HolomorphicFunction ℂ B ↦ holomorphicPullback hp f • u) := by
  constructor
  · intro f g hfg
    apply hb.injective
    exact smul_left_injective_of_dense (h.dense hd) hfg
  · intro v
    obtain ⟨n, hn⟩ := h.bounded
    obtain ⟨g, hg⟩ := exists_smul_eq_of_divides_scalar hn v
    obtain ⟨f, rfl⟩ := hb.surjective g
    obtain ⟨f, hf⟩ := h.exists_smul_of_pow_smul ht hd hg
    exact ⟨f, hf.symm⟩

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem bijective_smul_pullback_of_frame (hb : Bijective (holomorphicPullback hp))
    (h : ∀ x, u.val x ≠ 0) :
    Bijective (fun f : HolomorphicFunction ℂ B ↦ holomorphicPullback hp f • u) := by
  have he : Bijective (L.frameEquiv u h) := (L.frameEquiv u h).bijective
  exact he.comp hb

end ComplexGeometry.LineCocycle
