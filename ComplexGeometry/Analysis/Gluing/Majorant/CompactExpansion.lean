module

import ComplexGeometry.Analysis.Gluing.Majorant.UniformExpansion
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniform Taylor bounds over a compact set
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal
open Filter

namespace ComplexGeometry.SeriesMajorant

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable [CompleteSpace W] {f : V → W} {K : Set V}

theorem compact_expansion (hK : IsCompact K) (h : AnalyticOnNhd ℂ f K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∃ p : FormalMultilinearSeries ℂ V W,
      HasFPowerSeriesAt f p x ∧ ∀ n : ℕ, ‖p n‖ ≤ D * D ^ n := by
  let P (D : ℝ) (x : V) := ∃ p : FormalMultilinearSeries ℂ V W,
    HasFPowerSeriesAt f p x ∧ ∀ n : ℕ, ‖p n‖ ≤ D * D ^ n
  have hm {D E : ℝ} {x : V} (hd : 1 ≤ D) (he : D ≤ E) (hp : P D x) : P E x := by
    obtain ⟨p,hp,hb⟩ := hp
    refine ⟨p,hp,fun n ↦ (hb n).trans ?_⟩
    have := zero_le_one.trans hd
    have := le_trans (zero_le_one.trans hd) he
    gcongr
  refine hK.induction_on (p := fun S ↦ ∃ D, 1 ≤ D ∧ ∀ x ∈ S, P D x) ?_ ?_ ?_ ?_
  · exact ⟨1,le_rfl,fun _ hx ↦ False.elim hx⟩
  · rintro S T hST ⟨D,hD,hp⟩
    exact ⟨D,hD,fun x hx ↦ hp x (hST hx)⟩
  · rintro S T ⟨D,hD,hs⟩ ⟨E,hE,ht⟩
    refine ⟨max D E,hD.trans (le_max_left _ _),fun x hx ↦ ?_⟩
    exact hx.elim (fun h ↦ hm hD (le_max_left _ _) (hs _ h))
      (fun h ↦ hm hE (le_max_right _ _) (ht _ h))
  · intro x hx
    obtain ⟨D,hD,hd⟩ := local_expansion (h x hx)
    exact ⟨{y | P D y},mem_nhdsWithin_of_mem_nhds hd,D,hD,fun _ hy ↦ hy⟩

theorem compact_offset_expansion (hK : IsCompact K) (h : AnalyticOnNhd ℂ f K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∃ p : FormalMultilinearSeries ℂ V W,
      HasFPowerSeriesAt (fun v ↦ f (v+x) - f x) p 0 ∧
      ∀ n : ℕ, 0 < n → ‖p n‖ ≤ D * D ^ n := by
  obtain ⟨D,hD,hd⟩ := compact_expansion hK h
  refine ⟨D,hD,fun x hx ↦ ?_⟩
  obtain ⟨p,hp,hb⟩ := hd x hx
  have he : HasFPowerSeriesAt (fun v ↦ f (v+x)) p 0 := by
    simpa only [sub_neg_eq_add,add_neg_cancel] using hp.comp_sub (-x)
  refine ⟨_,he.sub (hasFPowerSeriesAt_const (c := f x)),fun n hn ↦ ?_⟩
  change ‖p n - constFormalMultilinearSeries ℂ V (f x) n‖ ≤ _
  rw [constFormalMultilinearSeries_apply_of_ne_zero hn.ne',sub_zero]
  exact hb n

end ComplexGeometry.SeriesMajorant
