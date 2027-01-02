module

import ComplexGeometry.Surface.Divisor.Positive.Splitting
public import ComplexGeometry.Surface.Divisor.Cohomology.CompactThickening
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Connectedness for all positive multiples of a nef divisor of positive square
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

theorem connected_power_of_positive (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {s : K.sections} (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0)
    {m : ℕ} (hm : 0 < m) : (D.powSection m).IsNumericallyConnected d := by
  apply connected_of_positive ha (h.power m) _ _ _
  · rw [intersectionNumber_power_left,intersectionNumber_power_right]
    positivity
  · obtain ⟨x,hx⟩ := hz
    exact ⟨x, by simp [powSection_apply,hx,zero_pow hm.ne']⟩

/-- A nonempty subdivisor with nonpositive intersection with the residual part
inherits nonnegativity on curves and positive square from the full divisor. -/
theorem nefOnCurves_and_pos_of_split_nonpos (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {t : L.sections} {f : L.Hom K} (ht : t ≠ 0) (hf : f ≠ 0)
    (htz : ∃ x, t.val x = 0) (hle : K.intersectionNumber d L ≤ L.intersectionNumber d L) :
    L.IsNefOnCurves d ∧ 0 < L.intersectionNumber d L := by
  have hn : ∀ x, f.val x ≠ 0 := by
    intro x hx
    have hh := positive_split ha h hp ht hf htz ⟨x,hx⟩
    rw [intersectionNumber_homLine_right, intersectionNumber_comm d L K] at hh
    omega
  let e : L.Iso K := ⟨f,hn⟩
  constructor
  · intro S C hi
    rw [e.intersectionNumber_left]
    exact h C hi
  · rw [e.intersectionNumber_left,e.intersectionNumber_right]
    exact hp

end ComplexGeometry.SurfaceIndex
