module

import ComplexGeometry.Surface.Inoue.Upper.VerticalCommutator
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Analysis.Lattice.Affine.PlaneAffine
import ComplexGeometry.Surface.Kodaira.Shear.ShearedDeck

/-!
# Preservation of the lifted fibration under every deck transformation

The base coordinate on a lifted fiber is affine by lattice periodicity
of its derivative. A surviving vertical commutator supplies a nonzero
period, forcing this affine function to be constant.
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

omit [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B] in
theorem vertical_increments (g : deck (π ∘ t.proj)) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ F, ∃ l : deck t.proj, ∀ z w : ℂ,
      g • (z, w + n • v) = l • (g • (z, w)) := by
  obtain ⟨n, hn, hp⟩ := h.exists_conjugate_power t
  refine ⟨n, hn, fun v hv ↦ ?_⟩
  let u := Multiplicative.ofAdd (⟨v, hv⟩ : F)
  obtain ⟨l, hl⟩ := hp g (t.vertical u)
  refine ⟨l, fun z w ↦ ?_⟩
  have he := conjugate_smul t hl (z, w)
  rw [← map_pow, t.vertical_smul, toAdd_pow] at he
  change g • ((0, n • v) + (z, w)) = _ at he
  simpa only [Prod.mk_add_mk, zero_add, add_comm (n • v)] using he

theorem preserves_fibers (g : deck (π ∘ t.proj)) (x : ℂ × ℂ) :
    (g • x).1 = (g • (x.1, (0 : ℂ))).1 := by
  obtain ⟨n, hn, hp⟩ := h.vertical_increments t g
  let φ := fun w : ℂ ↦ (g • (x.1, w)).1
  have hd : Differentiable ℂ φ :=
    t.differentiable_fst_vertical h.localDiffeomorph h.primary.1.dimension g x.1
  obtain ⟨c, hc, _⟩ := affine_of_plane_periods F B hd hn (by
    intro v hv w
    obtain ⟨l, hl⟩ := hp v hv
    unfold φ
    rw [hl, t.fst_smul, add_sub_cancel_right]
    exact (t.displacement l).toAdd.property)
  obtain ⟨v, w, hne, hv, _⟩ := h.exists_vertical_pair t g
  have he : φ v.toAdd.val = φ 0 := by
    have h' := congrArg Prod.fst (hv (x.1, 0))
    simpa only [Prod.mk_add_mk, zero_add, add_zero, Prod.fst_add] using h'
  rw [hc v.toAdd.val, add_eq_right] at he
  have hz := (mul_eq_zero.mp he).resolve_right hne
  change φ x.2 = φ 0
  rw [hc x.2, hz, zero_mul, zero_add]

theorem affine_base (g : deck (π ∘ t.proj)) :
    ∃ c : ℂ, (∀ x : ℂ × ℂ, (g • x).1 = c * x.1 + (g • (0 : ℂ × ℂ)).1) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ v ∈ B, n • (c * v) ∈ B := by
  obtain ⟨n, hn, hp⟩ := h.exists_conjugate_power t
  let φ := fun z : ℂ ↦ (g • (z, (0 : ℂ))).1
  have hd : Differentiable ℂ φ := t.differentiable_induced_base h.localDiffeomorph
    h.primary.1.dimension g (a := φ) (h.preserves_fibers t g)
  obtain ⟨c, hc, hL⟩ := affine_of_plane_periods B B hd hn (by
    intro v hv z
    obtain ⟨k, hk⟩ := t.displacement_surjective (Multiplicative.ofAdd (⟨v, hv⟩ : B))
    obtain ⟨l, hl⟩ := hp g k
    have he := congrArg Prod.fst (conjugate_smul t hl (z, 0))
    rw [h.preserves_fibers t g (k ^ n • _), t.fst_smul, map_pow, hk, toAdd_pow, t.fst_smul] at he
    change φ (n • v + z) = (t.displacement l).toAdd.val + φ z at he
    rw [add_comm z, he, add_sub_cancel_right]
    exact (t.displacement l).toAdd.property)
  refine ⟨c, fun x ↦ ?_, n, hn, hL⟩
  exact (h.preserves_fibers t g x).trans (hc x.1)

end IsPrimaryKodairaCover

end ComplexGeometry
