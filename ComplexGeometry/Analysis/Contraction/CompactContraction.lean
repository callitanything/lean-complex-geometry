module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf

/-!
# Convergence of iterates on compact subsets
-/

@[expose] public section

open Function Set Metric Filter
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- The forward iterates converge to zero uniformly on each compact set. -/
def ContractsToZero (A : E → E) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ U ∈ 𝓝 (0 : E), ∀ᶠ n : ℕ in atTop, MapsTo A^[n] K U

variable {A : E → E}

theorem ContractsToZero.shrinksUnitBall [ProperSpace E] (h : ContractsToZero A) :
    ShrinksUnitBall A :=
  fun _ hε ↦ (h _ (isCompact_closedBall _ _) _ (ball_mem_nhds _ hε)).exists

theorem contractsToZero_of_trapping (hc : Continuous A)
    (ha : MapsTo A (closedBall 0 1) (ball 0 1))
    (hs : ShrinksUnitBall A) (he : ∀ x, ∃ n : ℕ, A^[n] x ∈ closedBall 0 1) :
    ContractsToZero A := by
  let V (n : ℕ) := A^[n] ⁻¹' ball (0 : E) 1
  have hmono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change A^[n + 1] x ∈ ball 0 1
    rw [iterate_succ_apply']
    exact ha (ball_subset_closedBall hx)
  intro K hK U hU
  have hcov : K ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n, hn⟩ := he x
    exact mem_iUnion.mpr ⟨n + 1, by
      change A^[n + 1] x ∈ ball 0 1
      rw [iterate_succ_apply']
      exact ha hn⟩
  obtain ⟨N, hN⟩ := hK.elim_directed_cover V
    (fun n ↦ isOpen_ball.preimage (hc.iterate n)) hcov hmono.directed_le
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := hs ε hε
  filter_upwards [eventually_ge_atTop (N + k)] with n hn
  intro x hx
  rw [show n = k + (n - k) by omega, iterate_add_apply]
  exact hsub (hk (ball_subset_closedBall (hmono (show N ≤ n - k by omega) (hN hx))))

theorem ContractsToZero.iterate (h : ContractsToZero A) {d : ℕ} (hd : 0 < d) :
    ContractsToZero A^[d] := by
  intro K hK U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h K hK U hU)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [← iterate_mul]
  exact hN _ (hm.trans (Nat.le_mul_of_pos_left _ hd))

/-- Passing to a positive power does not affect the contraction condition. -/
theorem contractsToZero_of_iterate (hc : Continuous A) {d : ℕ} (hd : 0 < d)
    (h : ContractsToZero A^[d]) : ContractsToZero A := by
  intro K hK U hU
  let W : Set E := ⋃ j : Fin d, A^[j.val] '' K
  have hW : IsCompact W := isCompact_iUnion (fun j ↦ hK.image (hc.iterate j.val))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h W hW U hU)
  filter_upwards [eventually_ge_atTop (d * N)] with n hn
  intro x hx
  rw [← Nat.div_add_mod n d, iterate_add_apply, iterate_mul]
  exact hN (n / d) ((Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm]))
    (mem_iUnion.mpr ⟨⟨n % d, Nat.mod_lt n hd⟩, x, hx, rfl⟩)

end ComplexGeometry
