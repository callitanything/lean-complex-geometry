module

public import ComplexGeometry.Topology.FiberBundle.Transport.FiberTransport
public import ComplexGeometry.Topology.Map.Compact.CompatibleFamilies
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Global fiber coordinates over a vector space

A sequence of compactly supported deformations, stationary on larger and
larger balls, transports coordinates from the origin to the whole space.
-/

public section

open Function Metric Set

namespace ComplexGeometry

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private noncomputable def cutoffPoint (n : ℕ) (x : D) : D :=
  if n = 0 then 0 else min 1 (max 0 ((n : ℝ) + 1 - ‖x‖)) • x

private theorem continuous_cutoffPoint (n : ℕ) : Continuous (cutoffPoint (D := D) n) := by
  unfold cutoffPoint
  split <;> fun_prop

private theorem cutoffPoint_in {n : ℕ} {x : D} (h : ‖x‖ < (n : ℝ)) : cutoffPoint n x = x := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (norm_nonneg x).not_gt (by simpa using h)
  have ht : 1 ≤ max 0 ((n : ℝ) + 1 - ‖x‖) :=
    le_trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1 - ‖x‖) (le_max_right _ _)
  simp only [cutoffPoint, ite_eq_right hn, min_eq_left ht, one_smul]

private theorem cutoffPoint_out {n : ℕ} {x : D} (h : (n : ℝ) + 1 ≤ ‖x‖) :
    cutoffPoint n x = 0 := by
  simp [cutoffPoint, max_eq_left (sub_nonpos.mpr h)]

variable {F Y B ι : Type*} [TopologicalSpace F] [TopologicalSpace Y] [TopologicalSpace B]
  {U : ι → Set B} {R : B → (F → Y) → Prop} {q : D → B} [ProperSpace D]

theorem exists_global_fiber_coordinates (hq : Continuous q)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ b, ∃ i, b ∈ U i) (T : ∀ i, FiberTransport R (U i))
    {e₀ : F → Y} (he : Continuous e₀) (hr : R (q 0) e₀) :
    ∃ e : D → F → Y, Continuous (uncurry e) ∧ ∀ x, R (q x) (e x) := by
  let P := fun (n : ℕ) (e : D → F → Y) ↦
    Continuous (uncurry e) ∧ ∀ x, R (q (cutoffPoint n x)) (e x)
  have h₀ : ∃ e, P 0 e := by
    refine ⟨fun _ ↦ e₀, he.comp continuous_snd, fun x ↦ ?_⟩
    simpa [cutoffPoint] using hr
  have hs (n : ℕ) (e) (hp : P n e) :
      ∃ g, P (n + 1) g ∧ ∀ x : D, ‖x‖ < (n : ℝ) → g x = e x := by
    let H := fun (t : ℝ) (x : D) ↦
      q (cutoffPoint n x + t • (cutoffPoint (n + 1) x - cutoffPoint n x))
    have hH : Continuous (uncurry H) := by
      have ha := continuous_cutoffPoint (D := D) n
      have hb := continuous_cutoffPoint (D := D) (n + 1)
      dsimp only [uncurry, H]
      fun_prop
    have hz (x : D) : H 0 x = q (cutoffPoint n x) := by simp [H]
    have hu (x : D) : H 1 x = q (cutoffPoint (n+1) x) := by simp [H]
    let K := closedBall (0 : D) ((n : ℝ) + 2)
    let A := {x : D | ‖x‖ < (n : ℝ)}
    have hK : ∀ x ∉ K, ∀ t, H t x = H 0 x := by
      intro x hx t
      simp only [K, mem_closedBall, dist_zero_right, not_le] at hx
      have ha : cutoffPoint n x = 0 := cutoffPoint_out (by linarith)
      have hb : cutoffPoint (n+1) x = 0 := cutoffPoint_out (by push_cast; linarith)
      simp [H, ha, hb]
    have hA : ∀ x ∈ A, ∀ t, H t x = H 0 x := by
      intro x hx t
      change ‖x‖ < (n : ℝ) at hx
      have hb : cutoffPoint (n+1) x = x := cutoffPoint_in (by push_cast; linarith)
      simp [H, cutoffPoint_in hx, hb]
    obtain ⟨g, hg, hg', hge⟩ := exists_transport_along_homotopy (isCompact_closedBall _ _)
      ho hc T hH hK hA hp.1 (fun x ↦ by rw [hz]; exact hp.2 x)
    exact ⟨g, ⟨hg, fun x ↦ hu x ▸ hg' x⟩, fun _ h ↦ hge h⟩
  obtain ⟨e, he, he'⟩ := exists_continuous_of_compatible_extensions P h₀ (fun _ _ h ↦ h.1) hs
  refine ⟨e, he, fun x ↦ ?_⟩
  obtain ⟨n, g, hx, hg, hge⟩ := he' x
  rw [hge]
  simpa only [cutoffPoint_in hx] using hg.2 x

end ComplexGeometry
