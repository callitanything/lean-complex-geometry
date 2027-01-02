module

import ComplexGeometry.Surface.Ruled.Rational.FiberDegreeOne
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.Adjoint.Sections
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Two independent sections modulo a fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type} {F : LineCocycle E X ι}

/-- Twisting a degree-one line by the fiber increases its Riemann–Roch
term by four in the doubled formula. If every jump were at most one,
the section count would contradict that formula for a large twist. -/
theorem IsNefOnCurves.exists_jump_of_isotropic (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (κ : Type) (A : LineCocycle E X κ), F.intersectionNumber d A = 1 ∧
      finrank ℂ A.sections + 1 < finrank ℂ (F.tensor A).sections := by
  have hn : (canonicalLine E X).intersectionNumber d F < 0 := hk.trans_lt (by decide)
  have hz := h.subsingleton_holomorphic_two_of_negative hn hne
  obtain ⟨H,hH⟩ := exists_intersection_one_of_isotropic ha hz hf hk
  let c := H.intersectionNumber d H - (canonicalLine E X).intersectionNumber d H
  by_contra! hb
  have step (n : ℕ) : ∃ (κ : Type) (A : LineCocycle E X κ), F.intersectionNumber d A = 1 ∧
      A.intersectionNumber d A - (canonicalLine E X).intersectionNumber d A = c + 4 * n ∧
      finrank ℂ A.sections ≤ finrank ℂ H.sections + n := by
    induction n with
    | zero => exact ⟨X,H,hH,by simp [c],by simp⟩
    | succ n ih =>
      obtain ⟨κ,A,hA,he,hl⟩ := ih
      refine ⟨_,F.tensor A,?_,?_,(hb κ A hA).trans (by omega)⟩
      · rw [intersectionNumber_tensor_right,hf,hA,zero_add]
      · rw [intersectionNumber_tensor_left,intersectionNumber_tensor_right,
          intersectionNumber_tensor_right,intersectionNumber_tensor_right,
          intersectionNumber_comm d A F,hf,hA,hk]
        omega
  let n := finrank ℂ H.sections + finrank ℂ (holomorphicCohomology E X 1) + c.natAbs + 1
  obtain ⟨κ,A,hA,he,hl⟩ := step n
  have hh := h.many_sections_or_excess ha hn (L := A) (by rw [hA]; decide)
    (finrank ℂ H.sections + n) (by rw [he]; dsimp [n]; omega)
  exact hl.not_gt (hh.resolve_right hne)

end ComplexGeometry.LineCocycle
