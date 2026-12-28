module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Gluing continuous families along an exhaustion by balls
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

theorem exists_continuous_of_compatible_extensions
    {D F Y : Type*} [NormedAddCommGroup D] [TopologicalSpace F] [TopologicalSpace Y]
    (P : ℕ → (D → F → Y) → Prop) (h₀ : ∃ f, P 0 f)
    (hc : ∀ n f, P n f → Continuous (uncurry f))
    (hs : ∀ n f, P n f → ∃ g, P (n + 1) g ∧ ∀ x : D, ‖x‖ < (n : ℝ) → g x = f x) :
    ∃ f : D → F → Y, Continuous (uncurry f) ∧
      ∀ x : D, ∃ (n : ℕ) (g : D → F → Y), ‖x‖ < (n : ℝ) ∧ P n g ∧ f x = g x := by
  classical
  let initial : {f // P 0 f} := ⟨Classical.choose h₀, Classical.choose_spec h₀⟩
  let step (n : ℕ) (f : {f // P n f}) : {g // P (n + 1) g} :=
    ⟨Classical.choose (hs n f.val f.property), (Classical.choose_spec (hs n f.val f.property)).1⟩
  let seq : ∀ n, {f // P n f} := Nat.rec initial step
  have hstep (n : ℕ) (x : D) (hx : ‖x‖ < (n : ℝ)) :
      (seq (n + 1)).val x = (seq n).val x :=
    (Classical.choose_spec (hs n (seq n).val (seq n).property)).2 x hx
  have hcompat (n k : ℕ) (h : n ≤ k) (x : D) (hx : ‖x‖ < (n : ℝ)) :
      (seq k).val x = (seq n).val x := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      calc
        (seq (k + 1)).val x = (seq k).val x := hstep k x (lt_of_lt_of_le hx (by exact_mod_cast hnk))
        _ = (seq n).val x := ih
  let N (x : D) : ℕ := Classical.choose (exists_nat_gt ‖x‖)
  have hN (x : D) : ‖x‖ < (N x : ℝ) := Classical.choose_spec (exists_nat_gt ‖x‖)
  let f : D → F → Y := fun x ↦ (seq (N x)).val x
  have hlocal (x : D) (n : ℕ) (hx : ‖x‖ < (n : ℝ)) : f x = (seq n).val x := by
    rcases le_total n (N x) with h | h
    · exact hcompat n (N x) h x hx
    · exact (hcompat (N x) n h x (hN x)).symm
  refine ⟨f, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro xy
    obtain ⟨n, hn⟩ := exists_nat_gt ‖xy.1‖
    have hU : {z : D × F | ‖z.1‖ < (n : ℝ)} ∈ 𝓝 xy := by
      have hn' : xy.1 ∈ Metric.ball (0 : D) n := by simpa [Metric.mem_ball, dist_zero_right] using hn
      have ho : IsOpen (Prod.fst ⁻¹' Metric.ball (0 : D) n : Set (D × F)) :=
        Metric.isOpen_ball.preimage continuous_fst
      have hm := ho.mem_nhds hn'
      have heq : (Prod.fst ⁻¹' Metric.ball (0 : D) n : Set (D × F)) =
          {z : D × F | ‖z.1‖ < (n : ℝ)} := by
        ext z
        simp [Metric.mem_ball, dist_zero_right]
      exact heq ▸ hm
    have he : uncurry f =ᶠ[𝓝 xy] uncurry (seq n).val := by
      filter_upwards [hU] with z hz
      exact congrFun (hlocal z.1 n hz) z.2
    exact ((hc n (seq n).val (seq n).property).continuousAt).congr_of_eventuallyEq he
  · intro x
    refine ⟨N x, (seq (N x)).val, hN x, (seq (N x)).property, rfl⟩

end ComplexGeometry
