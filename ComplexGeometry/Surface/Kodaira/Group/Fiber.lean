module

import ComplexGeometry.Surface.Kodaira.Base
public import ComplexGeometry.Surface.EllipticBundle.Deck
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Analysis.Lattice.Affine.PlaneAffine
import ComplexGeometry.Surface.Inoue.Upper.VerticalCommutator
import ComplexGeometry.Surface.Kodaira.Shear.ShearedDeck
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck

/-!
# Translations along the fibers of a primary Kodaira cover

A common commutator determines the constant linear coefficient on
all fibers. For translations on the base it forces coefficient one.
Otherwise the base map has a fixed point, where freeness forces the
same conclusion.
-/

public section

open Function Filter Set Module
open scoped Manifold ContDiff Topology commutatorElement

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {π : X → Y}

namespace IsPrimaryKodairaCover

variable [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B]
  (h : IsPrimaryKodairaCover E π)

include h

theorem affine_fiber (g : deck (π ∘ t.proj)) (z : ℂ) :
    ∃ c : ℂ, ∀ w : ℂ, (g • (z, w)).2 = c * w + (g • (z, (0 : ℂ))).2 := by
  obtain ⟨n, hn, hp⟩ := h.vertical_increments t g
  let φ := fun w : ℂ ↦ (g • (z, w)).2
  have hd : Differentiable ℂ φ := t.differentiable_snd_vertical h.localDiffeomorph
    h.primary.1.dimension g (a := fun v ↦ (g • (v, (0 : ℂ))).1) (h.preserves_fibers t g) z
  obtain ⟨c, hc, _⟩ := affine_of_plane_periods F F hd hn (by
    intro v hv w
    obtain ⟨l, hl⟩ := hp v hv
    have he := deck.proj_smul l (g • (z, w))
    rw [← hl] at he
    have hh : (g • (z, w + n • v)).1 = (g • (z, w)).1 :=
      (h.preserves_fibers t g _).trans (h.preserves_fibers t g (z, w)).symm
    apply (t.vertical_eq_iff (g • (z, w)).1 _ _).mp
    unfold φ
    conv_lhs => rw [← hh]
    exact he)
  exact ⟨c, hc⟩

theorem exists_fiber_slope (g : deck (π ∘ t.proj)) :
    ∃ c : ℂ, (∀ x : ℂ × ℂ, (g • x).2 = c * x.2 + (g • (x.1, (0 : ℂ))).2) ∧
      ((∃ b : ℂ, ∀ x : ℂ × ℂ, (g • x).1 = x.1 + b) → c = 1) := by
  obtain ⟨v, w, hv, he, hb⟩ := h.exists_vertical_pair t g
  choose c hc using h.affine_fiber t g
  have hcw (z : ℂ) : c z * v.toAdd.val = w.toAdd.val := by
    have hsw := congrArg Prod.snd (he (z, 0))
    simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.snd_add] at hsw
    rw [hc, add_left_inj] at hsw
    exact hsw
  refine ⟨c 0, fun x ↦ ?_, fun ha ↦ ?_⟩
  · have hconst : c x.1 = c 0 := mul_right_cancel₀ hv ((hcw x.1).trans (hcw 0).symm)
    exact (hc x.1 x.2).trans (by rw [hconst])
  · exact mul_right_cancel₀ hv (by rw [hcw, hb ha, one_mul])

omit h in
private theorem fixed_affine {a : ℂ} (ha : a ≠ 1) (b : ℂ) : ∃ z : ℂ, a * z + b = z := by
  let z := b / (1 - a)
  have hz : z - a * z = b := by
    simpa only [sub_mul, one_mul] using mul_div_cancel₀ b (sub_ne_zero.mpr ha.symm)
  exact ⟨z, by linear_combination -hz⟩

theorem snd_smul (g : deck (π ∘ t.proj)) (x : ℂ × ℂ) :
    (g • x).2 = x.2 + (g • (x.1, (0 : ℂ))).2 := by
  obtain ⟨c, hc, ht⟩ := h.exists_fiber_slope t g
  suffices h₁ : c = 1 by rw [hc x, h₁, one_mul]
  obtain ⟨a, ha, _⟩ := h.affine_base t g
  by_cases h₀ : a = 1
  · exact ht ⟨_, fun y ↦ by rw [ha y, h₀, one_mul]⟩
  by_contra h₁
  obtain ⟨z, hz⟩ := fixed_affine h₀ (g • (0 : ℂ × ℂ)).1
  obtain ⟨w, hw⟩ := fixed_affine h₁ (g • (z, (0 : ℂ))).2
  have hf : g • (z, w) = (z, w) := Prod.ext ((ha _).trans hz) ((hc _).trans hw)
  have hg : g = 1 := (existsUnique_smul_of_quotient (h.quotient t) (z,w) (z,w) rfl).unique
    hf (one_smul _ _)
  apply h₁
  exact ht ⟨0, fun y ↦ by rw [hg, one_smul, add_zero]⟩

theorem central_vertical (v : Multiplicative F) :
    deckPostcomp t.proj π (t.vertical v) ∈ Subgroup.center (deck (π ∘ t.proj)) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  change g • (t.vertical v • x) = t.vertical v • (g • x)
  rw [t.vertical_smul, t.vertical_smul]
  apply Prod.ext
  · rw [h.preserves_fibers t g, Prod.fst_add, zero_add, Prod.fst_add, zero_add]
    exact (h.preserves_fibers t g x).symm
  · rw [h.snd_smul t g, Prod.snd_add, Prod.fst_add, zero_add, Prod.snd_add, h.snd_smul t g x,
      add_assoc]

end IsPrimaryKodairaCover

end ComplexGeometry
