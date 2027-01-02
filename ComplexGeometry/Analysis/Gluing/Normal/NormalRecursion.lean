module

import ComplexGeometry.Analysis.Gluing.Normal.NormalObstruction
public import ComplexGeometry.Analysis.Gluing.Majorant.MajorantSequence
public import ComplexGeometry.Analysis.Gluing.Normal.NormalTransitions
import ComplexGeometry.Analysis.Gluing.Arc.ArcCompatibility

/-!
# Successive solutions of the coordinate equations

The first coefficient lifts the prescribed normal direction. The same
linear estimate applies in every higher degree.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

open SeriesMajorant

namespace LinearPatches

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {J : LinearPatches A V}

namespace Changes

variable (G : Changes J) {b : ℕ → ℝ} {a : ℕ → ι → ℂ → V} {n : ℕ}

structure Step (P : J.NegativeNormal) (b : ℕ → ℝ) (a : ℕ → ι → ℂ → V) (n : ℕ) : Prop where
  bound : A.Bounded n (b n) (a n)
  zero : n = 0 → a n = 0
  first : n = 1 → ∀ {i z}, z ∈ A.U i → P.project i z (a n i z) = 1
  fits : 0 < n → G.Fits a n

variable {P : J.NegativeNormal}

theorem step_congr {c : ℕ → ι → ℂ → V} (he : ∀ k ≤ n, a k = c k)
    (h : G.Step P b a n) : G.Step P b c n where
  bound := he n le_rfl ▸ h.bound
  zero hn := (he n le_rfl).symm.trans (h.zero hn)
  first := by
    intro hn i z hi
    rw [← he n le_rfl,h.first hn hi]
  fits hn := G.fits_congr he (h.fits hn)

theorem step_zero {M K : ℝ} (h : Majorizes M K G.scale b) (a : ℕ → ι → ℂ → V) :
    G.Step P b (update a 0 0) 0 where
  bound := by
    rw [h.zero,update_self]
    exact ⟨fun _ ↦ analyticAt_const,fun _ ↦ by simp⟩
  zero _ := update_self _ _ _
  first hn := absurd hn (by decide)
  fits hn := absurd hn (lt_irrefl _)

theorem step_one {M K : ℝ} (h : Majorizes M K G.scale b) (a : ℕ → ι → ℂ → V)
    {d : ι → ℂ → V} (hd : A.Bounded 1 M d)
    (hp : ∀ {i z}, z ∈ A.U i → P.project i z (d i z) = 1)
    (he : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → d i z = J.move i j z (d j z)) :
    G.Step P b (update a 1 d) 1 where
  bound := by rwa [h.one,update_self]
  zero hn := absurd hn (by decide)
  first := by
    intro _ i z hi
    rw [update_self,hp hi]
  fits := by
    intro _ i j z hi hj
    rw [substArc_first _ (G.series hi hj),G.linear hi hj,update_self,he hi hj]

theorem step_higher [CompleteSpace V] {M C : ℝ}
    (hM : 1 ≤ M) (hC : 1 ≤ C) (h : Majorizes M (C * G.scale) G.scale b)
    (solve : ∀ {k : ℕ} {B : ℝ} {c : ι → ι → ℂ → V}, 0 ≤ B →
      J.BoundedCocycle (k+1) B c → ∃ u, A.Bounded (k+1) (C * B) u ∧
        ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → J.diff u i j z = c i j z)
    (hn : 2 ≤ n) (ha : ∀ k < n, G.Step P b a k) :
    ∃ u, G.Step P b (update a n u) n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hn' : 0 < k+1 := Nat.succ_pos _
  have hc := G.bounded_obstruction hn' ((ha _ hn').zero rfl)
    (fun m hm ↦ (ha m hm).bound) (fun m hm hm' ↦ (ha m hm').fits hm)
  have hR := zero_le_one.trans G.pos
  have hb := h.nonneg (zero_le_one.trans hM) (mul_nonneg (zero_le_one.trans hC) hR) hR
  obtain ⟨u,hu,he⟩ := solve (mul_nonneg hR (nonlinear_nonneg hR (fun m _ ↦ hb m))) hc
  refine ⟨u,?_,fun h ↦ by omega,fun h ↦ by omega,fun _ ↦ G.fits_update hn' he⟩
  rwa [h.higher _ hn,mul_assoc,update_self]

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
