module

public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import ComplexGeometry.Manifold.FiberBundle.Basic
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient

/-!
# Horizontal and vertical periods of a product covering

If every deck transformation translates the base and the kernel acts
by constant vertical translations, the two period subgroups describe
the projected fibers and their intersections with a vertical line.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

/-- Periods of the family of images of vertical lines under a map. -/
noncomputable def horizontalPeriods {Y : Type*} (P : ℂ × ℂ → Y) : Submodule ℤ ℂ :=
  translationPeriods (sliceImage P)

theorem mem_horizontalPeriods_of_shift {Y : Type*} {P : ℂ × ℂ → Y} {d : ℂ}
    {f : ℂ → ℂ} (hs : Surjective f) (he : ∀ z w, P (z + d, f w) = P (z, w)) :
    d ∈ horizontalPeriods P := by
  apply mem_translationPeriods.mpr
  intro z
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := hs u
    exact ⟨w, (he z w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨f w, he z w⟩

variable {Y : Type*} (P : ℂ × ℂ → Y)

/-- Common periods in the vertical variable. -/
def fiberPeriods : Submodule ℤ ℂ := translationPeriods (fun w z ↦ P (z, w))

/-- The deck group acts by translations on the base and the kernel
acts by translations independent of the base point. -/
structure TranslatesBase : Prop where
  horizontal : ∀ (g : deck P) (x : ℂ × ℂ), (g • x).1 = x.1 + (g • (0 : ℂ × ℂ)).1
  vertical : ∀ (g : deck P), (g • (0 : ℂ × ℂ)).1 = 0 →
    ∀ x : ℂ × ℂ, g • x = (0, (g • (0 : ℂ × ℂ)).2) + x

variable {P}

theorem mem_fiberPeriods_iff {u : ℂ} :
    u ∈ fiberPeriods P ↔ ∀ z w : ℂ, P (z, w + u) = P (z, w) :=
  ⟨fun h z w ↦ congrFun ((show Periodic (fun w z ↦ P (z, w)) u from h) w) z,
    fun h w ↦ funext fun z ↦ h z w⟩

theorem horizontalPeriods_of_deck_shift {g : deck P} {v : ℂ}
    (h : ∀ x : ℂ × ℂ, (g • x).1 = x.1 + v) : v ∈ horizontalPeriods P := by
  intro z
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    let x := g⁻¹ • (z + v, w)
    have he : g • x = (z + v, w) := smul_inv_smul _ _
    have hx : x.1 = z := add_right_cancel ((h x).symm.trans (congrArg Prod.fst he))
    refine ⟨x.2, ?_⟩
    change P (z, x.2) = P (z + v, w)
    rw [show (z, x.2) = x from Prod.ext hx.symm rfl, ← he, deck.proj_smul g]
  · rintro ⟨w, rfl⟩
    refine ⟨(g • (z, w)).2, ?_⟩
    change P (z + v, (g • (z, w)).2) = P (z, w)
    rw [show (z + v, (g • (z, w)).2) = g • (z, w) from Prod.ext (h (z, w)).symm rfl,
      deck.proj_smul g]

theorem exists_shift_of_mem_horizontalPeriods {v : ℂ} (hv : v ∈ horizontalPeriods P) :
    ∃ w : ℂ, P (v, w) = P 0 := by
  change P 0 ∈ sliceImage P v
  have h := (show Periodic (sliceImage P) v from hv) 0
  rw [zero_add] at h
  rw [h]
  exact ⟨0, rfl⟩

theorem horizontal_pow {g : deck P} {b : ℂ}
    (h : ∀ x : ℂ × ℂ, (g • x).1 = x.1 + b) (n : ℕ) (x : ℂ × ℂ) :
    (g ^ n • x).1 = x.1 + n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, h, ih, succ_nsmul, add_assoc]

theorem vertical_pow {g : deck P} {b : ℂ}
    (h : ∀ x : ℂ × ℂ, g • x = (0, b) + x) (n : ℕ) (x : ℂ × ℂ) :
    g ^ n • x = (0, n • b) + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, h, ih, ← add_assoc, succ_nsmul']
    congr 1
    simp

namespace TranslatesBase

variable [TopologicalSpace Y] (h : TranslatesBase P) (hq : IsQuotientCoveringMap P (deck P))

include h hq

theorem sub_mem_horizontalPeriods (x y : ℂ × ℂ) (he : P x = P y) :
    x.1 - y.1 ∈ horizontalPeriods P := by
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hq y x he.symm
  rw [← hg, h.horizontal, add_sub_cancel_left]
  exact horizontalPeriods_of_deck_shift (h.horizontal g)

theorem vertical_eq_iff (z u w : ℂ) : P (z, u) = P (z, w) ↔ u - w ∈ fiberPeriods P := by
  constructor
  · intro he
    obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hq (z, w) (z, u) he.symm
    have hz : (g • (0 : ℂ × ℂ)).1 = 0 := by
      have hf := h.horizontal g (z, w)
      rw [hg] at hf
      exact (add_eq_left.mp hf.symm)
    have hs : u - w = (g • (0 : ℂ × ℂ)).2 := by
      have hv := congrArg Prod.snd hg
      rw [h.vertical g hz, Prod.snd_add] at hv
      exact sub_eq_iff_eq_add.mpr hv.symm
    rw [hs, mem_fiberPeriods_iff]
    intro a b
    have hh := deck.proj_smul g (a, b)
    rw [h.vertical g hz, Prod.mk_add_mk, zero_add, add_comm _ b] at hh
    exact hh
  · intro he
    simpa using (mem_fiberPeriods_iff.mp he) z w

end TranslatesBase

end ComplexGeometry
