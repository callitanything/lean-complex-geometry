module

import ComplexGeometry.LineBundle.Growth.BallCover
import ComplexGeometry.LineBundle.Growth.JetDetection
import ComplexGeometry.Analysis.Jet.Dimension
public import ComplexGeometry.Analysis.Jet.Selection
public import ComplexGeometry.LineBundle.Growth.FramedBall

/-!
# Uniform polynomial bounds on powers of a holomorphic line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module Radial

variable {E X α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  [CompactSpace X] [T2Space X] (L : LineCocycle E X α)

/-- Count attained initial exponents on positive powers. The same bound
then holds up to a single constant for the dimension of global sections. -/
theorem exists_power_bound_of_indices (k : ℕ)
    (h : ∀ (P : L.FramedBall (finrank ℂ E)) (m N : ℕ), 0 < m →
      Nat.card (indices MonomialOrder.lex (P.localMap m) N) ≤ (N + 1) ^ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) ^ k := by
  obtain ⟨l, P, hcov⟩ := L.exists_framedBall_cover
  obtain ⟨D, hD⟩ := FramedBall.exists_jet_cutoff P hcov
  refine ⟨(l + 1) * (D + 1) ^ k, by positivity, fun m ↦ ?_⟩
  have hb (i : Fin l) : Nat.card (indices MonomialOrder.lex ((P i).localMap m) (D * m)) ≤
      (D * m + 1) ^ k := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa using (indices_bound MonomialOrder.lex ((P i).localMap 0) 0).2
    · exact h _ _ _ hm
  refine (finrank_le_of_jet_detection MonomialOrder.lex (fun i ↦ (P i).localMap m)
    (fun i ↦ (P i).analyticAt_localMap m) (hD m) hb).trans ?_
  rw [Fintype.card_fin, mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by nlinarith) _)

/-- On a compact Hausdorff complex manifold of dimension `d`, the dimension
of the space of sections of the `m`-th power is at most `C * (m + 1) ^ d`. -/
theorem exists_finrank_power_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤
      C * (m + 1) ^ finrank ℂ E := by
  apply L.exists_power_bound_of_indices
  intro P m N _
  simpa only [Fintype.card_fin] using (indices_bound MonomialOrder.lex (P.localMap m) N).2

end ComplexGeometry.LineCocycle
