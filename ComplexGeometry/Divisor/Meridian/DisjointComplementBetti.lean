module

import ComplexGeometry.Divisor.Meridian.ComplementBettiAdd
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# Removing disjoint smooth hypersurfaces with torsion Chern classes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ) {S : J → Set M}
  (hs : ∀ i, IsDefiningSection (s i) (S i)) (hp : Pairwise fun i j ↦ Disjoint (S i) (S j))

include e hs hp

theorem transverseLocus_eq_of_disjoint (i : J) : transverseLocus L s i = S i := by
  ext x
  refine ⟨fun h ↦ ((hs i).zero_iff x).mp (eq_zero_of_mem_transverseLocus h),fun hx ↦ ?_⟩
  have hz := ((hs i).zero_iff x).mpr hx
  refine ⟨fun j hj h ↦ ?_,exists_orderAlong_one e hz ((hs i).transverse _ hz)⟩
  exact Set.disjoint_left.mp (hp hj) (((hs j).zero_iff x).mp h) hx

variable [T2Space M] [ParacompactSpace M] [PreconnectedSpace M] [Finite J]

theorem firstBettiNumber_eq_add_of_disjoint
    (ht : ∀ i, ∃ n : ℕ, 0 < n ∧ n • (L i).firstChern = 0)
    (hv : ∀ x, x ∈ V ↔ ∀ i, x ∉ S i)
    (hn : (V : Set M).Nonempty) (hc : ∀ i, IsConnected (S i)) :
    firstBettiNumber V = firstBettiNumber M + (Nat.card J : ℕ∞) := by
  have hv' (x : M) : x ∈ V ↔ ∀ i, (s i).val x ≠ 0 :=
    (hv x).trans (forall_congr' fun i ↦ ((hs i).zero_iff x).not.symm)
  apply firstBettiNumber_eq_add_of_transverseLoci ht hv' hn
  · intro i
    rw [transverseLocus_eq_of_disjoint e hs hp]
    exact hc i
  · intro x hx
    have h : ¬ ∀ i, x ∉ S i := mt (hv x).mpr hx
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply subset_closure
    exact Set.mem_iUnion.mpr ⟨i,by rwa [transverseLocus_eq_of_disjoint e hs hp]⟩

end ComplexGeometry.LineCocycle
