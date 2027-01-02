module

import ComplexGeometry.Surface.Intersection.RankOne.Exclusion
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Intersection.Index.Determinant
import ComplexGeometry.Surface.Intersection.RankOne.Complement

/-!
# The pairing on all holomorphic line bundles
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {ν : Type*} {F : LineCocycle E M ν} {u : F.sections}
  (h : (H.power (-1)).IsNefOnCurves d)
  (hc : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → H.intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0)
  (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < F.intersectionNumber d F)
  (hf : ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
      F.intersectionNumber d B = 0)
  (hh : 0 < H.intersectionNumber d H)

include h hc hu hp hf hh

theorem intersection_eq_zero_of_orthogonal_or_excess (L : LineCocycle E M ι)
    {κ : Type*} {B : LineCocycle E M κ} (ho : H.intersectionNumber d B = 0) :
    L.intersectionNumber d B = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨R,r,hr,hR,he⟩ := exists_effective_orthogonal_complement h hc hu hp hf L
  rcases nowhere_zero_of_orthogonal_or_excess h hc hu hp hf hh hr hR with hv | he'
  · have ht : R.IsTrivial := ⟨r,hv⟩
    have hi := he B.centered ((B.centeredIso.intersectionNumber_right d H).trans ho)
    rw [B.centeredIso.intersectionNumber_right,intersectionNumber_tensor_left] at hi
    have hz : R.intersectionNumber d B = 0 := by simp [intersectionNumber,ht.eulerClass_eq_zero]
    exact Or.inl (by rwa [hz,add_zero] at hi)
  exact Or.inr he'

/-- Only a single positive effective reference line and the curves
of negative degree enter the orthogonality hypotheses. -/
theorem rank_one_pairing_or_excess (L : LineCocycle E M ι) {κ : Type*} (B : LineCocycle E M κ) :
    H.intersectionNumber d H * L.intersectionNumber d B =
      H.intersectionNumber d L * H.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have ho := (orthogonal_part H L d).1
  rcases intersection_eq_zero_of_orthogonal_or_excess h hc hu hp hf hh B ho with hz | he
  · rw [intersectionNumber_comm,intersectionNumber_homLine_left,intersectionNumber_power_left,
      intersectionNumber_power_left] at hz
    exact Or.inl (sub_eq_zero.mp hz)
  exact Or.inr he

end ComplexGeometry.LineCocycle
