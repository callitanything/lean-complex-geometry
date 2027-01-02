module

public import ComplexGeometry.Analysis.Gluing.Arc.TaylorArc
import ComplexGeometry.Analysis.Gluing.Majorant.RemainderBound

/-!
# Compatibility of coefficients under equal analytic germs

Substitution through a fixed degree can be tested on a polynomial arc.
Thus the coefficient identity for a composition of germs does not require
a convergent inner series.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal
open Filter

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {g : V → W} {h : W → Y} {f : V → Y}
  {q : FormalMultilinearSeries ℂ V W} {p : FormalMultilinearSeries ℂ W Y}
  {r : FormalMultilinearSeries ℂ V Y} {a : ℕ → V}

theorem substArc_of_germ [CompleteSpace V] (hg : HasFPowerSeriesAt g q 0)
    (hf : HasFPowerSeriesAt f r 0) (he : g 0 = 0)
    (hh : HasFPowerSeriesAt h p 0) (heq : h ∘ g =ᶠ[𝓝 0] f) (ha : a 0 = 0) (n : ℕ) :
    substArc p (substArc q a) n = substArc r a n := by
  let k := jet (n+1) a
  have hk := has_jet (n+1) a
  have h0 : k 0 = 0 := jet_zero ha _
  have hhg := hh
  rw [← he] at hhg
  have hp : HasFPowerSeriesAt (h ∘ g) (p.comp q) (k 0) := by
    rw [h0]
    exact hhg.comp hg
  have hfk : HasFPowerSeriesAt f r (k 0) := by rw [h0]; exact hf
  have ho : (h ∘ g) ∘ k =ᶠ[𝓝 0] f ∘ k :=
    heq.comp_tendsto (show Tendsto k (𝓝 0) (𝓝 0) by
      convert hk.analyticAt.continuousAt.tendsto using 2; exact h0.symm)
  have he' := (hp.comp hk).eq_formalMultilinearSeries_of_eventually (hfk.comp hk) ho
  have hu : ∀ m, 0 < m → m ≤ n → truncate (n+1) a m = a m :=
    fun m _ hm ↦ truncate_eq a (Nat.lt_succ_of_le hm)
  rw [substArc_comp, ← substArc_congr (p.comp q) hu, ← substArc_congr r hu, substArc, he']
  rfl

theorem substArc_first (a : ℕ → V) (hg : HasFPowerSeriesAt g q 0) :
    substArc q a 1 = fderiv ℂ g 0 (a 1) := by
  rw [substArc_succ _ _ one_pos, remainder_one, add_zero, hg.fderiv_eq]
  rfl

theorem substArc_split (a : ℕ → V) (hg : HasFPowerSeriesAt g q 0) {n : ℕ} (hn : 0 < n) :
    substArc q a n = fderiv ℂ g 0 (a n) + remainder q a n := by
  rw [substArc_succ _ _ hn,hg.fderiv_eq]
  rfl

theorem remainder_eq_jet [CompleteSpace V] [CompleteSpace W] (hg : HasFPowerSeriesAt g q 0)
    (ha : a 0 = 0) {n : ℕ} (hn : 0 < n) :
    remainder q a n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n (g ∘ jet n a) 0 := by
  have hg' : HasFPowerSeriesAt g q (jet n a 0) := by rwa [jet_zero ha]
  have he := coeff_at_zero (hg'.comp (has_jet n a)) n
  rw [← he]
  change _ = substArc q (truncate n a) n
  rw [substArc_split _ hg hn, truncate_zero a le_rfl, map_zero,zero_add]
  exact remainder_congr q fun k _ hk ↦ (truncate_eq a hk).symm

end ComplexGeometry.SeriesMajorant
