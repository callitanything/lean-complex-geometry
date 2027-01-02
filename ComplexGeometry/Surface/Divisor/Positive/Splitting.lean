module

import ComplexGeometry.Surface.Intersection.Index.IndexTheorem
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# A positive divisor cannot split into two nonzero orthogonal parts
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {d : finrank ℂ E = 2} {K : LineCocycle E X κ} {L : LineCocycle E X ι}

/-- Removing either of two nonempty effective pieces of a nef divisor with
positive square leaves a divisor which intersects that piece positively.
The two pieces may have common components. -/
theorem positive_split (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {t : L.sections} {f : L.Hom K} (ht : t ≠ 0) (hf : f ≠ 0)
    (htz : ∃ x, t.val x = 0) (hfz : ∃ x, f.val x = 0) :
    0 < L.intersectionNumber d (L.homLine K) := by
  have htK := h.intersection_nonneg (dense_nonzero ht)
  have hfK := h.intersection_nonneg (K := L.homLine K) (t := f) (dense_nonzero hf)
  rw [intersectionNumber_homLine_right, intersectionNumber_comm d L K]
  obtain ⟨x, hx⟩ := htz
  obtain ⟨y, hy⟩ := hfz
  rcases htK.eq_or_lt with h₀|h₀
  · exact sub_pos.mpr ((orthogonal_negative ha hp h₀.symm ht hx).trans_le htK)
  rcases hfK.eq_or_lt with h₁|h₁
  · have hlt := orthogonal_negative ha hp h₁.symm (s := f) hf hy
    rw [intersectionNumber_homLine_left, ← h₁, intersectionNumber_homLine_right,
      intersectionNumber_comm d L K] at hlt
    omega
  rw [intersectionNumber_homLine_right] at h₁
  have hh := intersection_index_inequality ha hp L
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ hp.le
  exact hh.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_right (sub_pos.mp h₁) h₀)

theorem connected_of_positive (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {s : K.sections} (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0) :
    D.IsNumericallyConnected d := by
  refine (D.isMConnected_iff_intersectionNumber d 1).mpr ⟨hz, ?_⟩
  intro μ J t f he ht hf
  have hn : s ≠ 0 := by
    obtain ⟨x,hx⟩ := D.dense.nonempty
    exact fun h ↦ hx (by rw [h]; rfl)
  have h₁ : t ≠ 0 := by
    intro h
    apply hn
    rw [← he,h,map_zero]
  have h₂ : f ≠ 0 := by
    intro h
    apply hn
    rw [← he,h]
    ext y
    rw [Hom.mapSections_apply]
    simp
  exact Int.add_one_le_of_lt (positive_split ha h hp h₁ h₂ ht hf)

end ComplexGeometry.SurfaceIndex
