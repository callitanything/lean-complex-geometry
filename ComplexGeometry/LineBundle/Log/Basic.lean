module

import ComplexGeometry.Manifold.Function.HolomorphicLog
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ANNS.ChapterI.LineExponential

/-!
# Lifting line bundle transitions to a holomorphic additive cocycle

Use a continuous nowhere vanishing section to take continuous local
logarithms. Their differences lift the holomorphic transitions, hence
are holomorphic. The chosen lifts add exactly on triple intersections.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open ANNS.LineClass

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)

/-- Normalized holomorphic logarithms of the transition functions that
satisfy the additive cocycle identity on all ordered triples. -/
structure LogAtlas where
  U : M → Opens M
  mem : ∀ i, i ∈ U i
  le : ∀ i, U i ≤ L.domain (L.indexAt i)
  log : M → M → M → ℂ
  regular : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (log i j) (↑(U i) ∩ ↑(U j))
  exp : ∀ i j x, x ∈ U i → x ∈ U j →
    (Exp (log i j x)).val = L.factor (L.indexAt j) (L.indexAt i) x
  add : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → log i j x + log j k x = log i k x

variable {L}

theorem IsContinuouslyTrivial.nonempty_logAtlas (h : L.IsContinuouslyTrivial) :
    Nonempty L.LogAtlas := by
  classical
  obtain ⟨s, hn, hc⟩ := h
  have hlift (i : M) : ∃ (U : Opens M) (g : M → ℂ), i ∈ U ∧
      (U : Set M) ⊆ L.domain (L.indexAt i) ∧ ContinuousOn g U ∧
      ∀ y ∈ U, (Exp (g y)).val = L.coeff s (L.indexAt i) y := by
    apply exists_local_exp_lift (L.domain (L.indexAt i)).isOpen (hc _) _ (L.mem_domain i)
    intro x hx
    exact (L.coeff_eq_zero_iff s hx).not.mpr (hn x)
  choose U g hmem hle hcont hexp using hlift
  have he (i j x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      (Exp (g i x - g j x)).val = L.factor (L.indexAt j) (L.indexAt i) x := by
    have hcj := L.coeff_change s (hle j hj) (hle i hi)
    have hne : L.coeff s (L.indexAt j) x ≠ 0 :=
      (L.coeff_eq_zero_iff s (hle j hj)).not.mpr (hn x)
    change Complex.exp ((g i x - g j x) * period) = _
    rw [sub_mul, Complex.exp_sub]
    change (Exp (g i x)).val / (Exp (g j x)).val = _
    rw [hexp i x hi, hexp j x hj, hcj]
    exact mul_div_cancel_right₀ _ hne
  refine ⟨{ U := U, mem := hmem, le := hle, log := (fun i j x ↦ g i x - g j x), regular := ?_, exp := he, add := ?_ }⟩
  · intro i j
    apply contMDiffOn_of_exp ((U i).isOpen.inter (U j).isOpen)
      ((hcont i).mono Set.inter_subset_left |>.sub ((hcont j).mono Set.inter_subset_right))
      (fun x hx ↦ he i j x hx.1 hx.2)
    exact (L.regular (L.indexAt j) (L.indexAt i)).mono (by
      intro x hx
      exact ⟨hle j hx.2, hle i hx.1⟩)
  · intro i j k x hi hj hk
    ring

namespace LogAtlas

variable (c : L.LogAtlas)

theorem iSup_eq_top : iSup c.U = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, c.mem x⟩

theorem self {i x : M} (hi : x ∈ c.U i) : c.log i i x = 0 := by
  have h := c.add i i i x hi hi hi
  linear_combination h

theorem reverse {i j x : M} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    c.log j i x = -c.log i j x := by
  have h := c.add i j i x hi hj hi
  rw [c.self hi] at h
  linear_combination h

end LogAtlas

end ComplexGeometry.LineCocycle
