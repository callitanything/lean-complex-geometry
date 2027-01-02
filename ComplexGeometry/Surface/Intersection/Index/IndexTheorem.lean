module

public import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
public import ComplexGeometry.Surface.Intersection.Index.Determinant
public import ComplexGeometry.Surface.Intersection.Index.EffectiveGrowth
public import ComplexGeometry.Surface.Intersection.Index.EffectiveOrthogonal
public import ComplexGeometry.Surface.Intersection.Index.Isotropic
public import ComplexGeometry.Surface.Intersection.Index.OrthogonalPencil
public import ComplexGeometry.Surface.Intersection.Index.PositiveOrthogonal
public import ComplexGeometry.Surface.Intersection.Index.PositiveSide
public import ComplexGeometry.Surface.Intersection.Index.Proportionality
public import ComplexGeometry.Surface.Intersection.Index.Radical
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import ComplexGeometry.Sheaf.Module.Rank.GlobalFrameDimension

/-!
# The index inequality and its equality case in algebraic dimension two
-/

@[expose] public noncomputable section

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open ComplexGeometry.LineCocycle

open Filter
variable {d : finrank ℂ E = 2}
  {ι μ κ τ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ} {B : LineCocycle E M κ}

theorem LineCocycle.intersection_index_inequality (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (L : LineCocycle E M ι) :
    A.intersectionNumber d A * L.intersectionNumber d L ≤ (A.intersectionNumber d L) ^ 2 := by
  rcases index_inequality_or_excess hx ha L with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.orthogonal_negative (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0)
    {s : L.sections} (hs : s ≠ 0) {x : M} (hz : s.val x = 0) :
    L.intersectionNumber d L < 0 := by
  rcases orthogonal_negative_or_excess hx ha ho hs hz with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.intersection_pos_of_proper (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (hl : 0 ≤ L.intersectionNumber d L)
    {t : A.sections} (ht : Dense {x | t.val x ≠ 0}) {s : L.sections} (hs : s ≠ 0)
    (hf : (commonZeros t s).Finite) {x : M} (hz : s.val x = 0) :
    0 < A.intersectionNumber d L := by
  rcases intersection_pos_or_excess_of_proper hx ha hl ht hs hf hz with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.isotropic_proportional (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (hl : L.intersectionNumber d L = 0)
    (hb : B.intersectionNumber d B = 0) (ho : L.intersectionNumber d B = 0)
    (J : LineCocycle E M τ) :
    A.intersectionNumber d B * L.intersectionNumber d J =
      A.intersectionNumber d L * B.intersectionNumber d J := by
  rcases isotropic_proportional_or_excess hx ha hl hb ho J with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.orthogonal_nonpos (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 := by
  rcases orthogonal_nonpos_or_excess hx ha ho with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.quadratic_growth (hx : algebraicDimension E M = 2) (h : A.IsNefOnCurves d)
    (hl : 0 < L.intersectionNumber d L) (hp : 0 < A.intersectionNumber d L) :
    (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2) := by
  rcases IsNefOnCurves.quadratic_growth_or_excess hx h hl hp with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.positive_side (hx : algebraicDimension E M = 2) (h : A.IsNefOnCurves d)
    (hl : 0 < L.intersectionNumber d L) (ha : 0 < A.intersectionNumber d A) :
    (0 < A.intersectionNumber d L ∧ (∀ n : ℤ, n < 0 → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2)) ∨
    (A.intersectionNumber d L < 0 ∧ (∀ n : ℤ, 0 < n → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power (-(n : ℤ))).sections ∧
        finrank ℂ (L.power (-(n : ℤ))).sections ≤ C * (n + 1) ^ 2)) := by
  rcases IsNefOnCurves.positive_side_or_excess hx h hl ha with h₁|h₂|⟨J,hJ⟩
  · exact Or.inl h₁
  · exact Or.inr h₂
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.proportional_of_index_eq (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A)
    (he : A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2)
    (B : LineCocycle E M κ) :
    A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B := by
  rcases proportional_or_excess_of_index_eq hx ha he B with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.index_eq_iff (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (L : LineCocycle E M ι) :
    (A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2 ↔
      ∀ B : LineCocycle E M M, A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B) := by
  rcases index_eq_iff_or_excess hx ha L with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem LineCocycle.orthogonal_radical (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0)
    (hl : L.intersectionNumber d L = 0) (B : LineCocycle E M κ) :
    L.intersectionNumber d B = 0 := by
  rcases orthogonal_radical_or_excess hx ha ho hl B with h₁|⟨J,hJ⟩
  · exact h₁
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

end ComplexGeometry
