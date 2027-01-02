module

import ComplexGeometry.Surface.Kodaira.Group.Fiber
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Algebra.Character.CharacterOrder
import ComplexGeometry.Analysis.Lattice.Affine.PlaneAffine
import ComplexGeometry.Manifold.Canonical.Descent.CoverVolume
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.Base
import ComplexGeometry.Surface.Kodaira.Shear.ShearedDeck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The canonical character of a quotient of a primary Kodaira surface

The linear part of the action on the lifted base preserves the base
lattice up to commensurability. It is trivial on the primary subgroup
and gives precisely the canonical character on the whole group.
-/

@[expose] public noncomputable section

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

/-- The linear coefficient on the lifted base. -/
def baseSlope (g : deck (π ∘ t.proj)) :=
  (g • ((1, 0) : ℂ × ℂ)).1 - (g • (0 : ℂ × ℂ)).1

include h

theorem baseSlope_spec (g : deck (π ∘ t.proj)) :
    (∀ x : ℂ × ℂ, (g • x).1 = baseSlope t g * x.1 + (g • (0 : ℂ × ℂ)).1) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ v ∈ B, n • (baseSlope t g * v) ∈ B := by
  obtain ⟨c, hc, hB⟩ := h.affine_base t g
  rw [show baseSlope t g = c by unfold baseSlope; rw [hc (1, 0), mul_one, add_sub_cancel_right]]
  exact ⟨hc, hB⟩

theorem baseSlope_mul (g l : deck (π ∘ t.proj)) :
    baseSlope t (g * l) = baseSlope t g * baseSlope t l := by
  conv_lhs => unfold baseSlope
  rw [mul_smul, mul_smul, (h.baseSlope_spec t g).1, (h.baseSlope_spec t g).1 (l • _),
    add_sub_add_right_eq_sub, ← mul_sub]
  rfl

theorem baseSlope_ne_zero (g : deck (π ∘ t.proj)) : baseSlope t g ≠ 0 := by
  have h₁ := h.baseSlope_mul t g g⁻¹
  rw [mul_inv_cancel, show baseSlope t (1 : deck (π ∘ t.proj)) = 1 by simp [baseSlope]] at h₁
  exact left_ne_zero_of_mul_eq_one h₁.symm

/-- The base multiplier, defined on the full deck group of the composite. -/
def baseCharacter (h : IsPrimaryKodairaCover E π) : deck (π ∘ t.proj) →* ℂˣ where
  toFun g := Units.mk0 _ (h.baseSlope_ne_zero t g)
  map_one' := Units.ext (by simp [baseSlope])
  map_mul' g l := Units.ext (h.baseSlope_mul t g l)

theorem baseCharacter_apply (g : deck (π ∘ t.proj)) :
    (h.baseCharacter t g : ℂ) = baseSlope t g := rfl

theorem fst_smul (g : deck (π ∘ t.proj)) (x : ℂ × ℂ) :
    (g • x).1 = (h.baseCharacter t g : ℂ) * x.1 + (g • (0 : ℂ × ℂ)).1 :=
  (h.baseSlope_spec t g).1 x

theorem baseCharacter_postcomp (k : deck t.proj) :
    h.baseCharacter t (deckPostcomp t.proj π k) = 1 := by
  apply Units.ext
  rw [h.baseCharacter_apply, baseSlope, deckPostcomp_smul, deckPostcomp_smul,
    t.fst_smul, t.fst_smul k 0]
  simp

theorem baseCharacter_finite : Finite (h.baseCharacter t).range := by
  obtain ⟨n, hn, hp⟩ := h.exists_power t
  have : NeZero n := ⟨hn.ne'⟩
  have hr : (h.baseCharacter t).range ≤ rootsOfUnity n ℂ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := hp g
    rw [mem_rootsOfUnity, ← map_pow, ← hk, h.baseCharacter_postcomp]
  exact Finite.of_injective (Subgroup.inclusion hr) (Subgroup.inclusion_injective _)

theorem baseCharacter_order :
    orderOf (h.baseCharacter t) = 1 ∨ orderOf (h.baseCharacter t) = 2 ∨
    orderOf (h.baseCharacter t) = 3 ∨ orderOf (h.baseCharacter t) = 4 ∨
    orderOf (h.baseCharacter t) = 6 := by
  have := h.baseCharacter_finite t
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (h.baseCharacter t).range)
  obtain ⟨g, hg⟩ := u.property
  have hc : 0 < orderOf (baseSlope t g) := by
    rw [← h.baseCharacter_apply, orderOf_units, hg, Subgroup.orderOf_coe, hu]
    exact Nat.card_pos
  rw [orderOf_character_eq_card_range, ← hu, ← Subgroup.orderOf_coe,
    ← hg, ← orderOf_units, h.baseCharacter_apply]
  obtain ⟨n, hn, hB⟩ := (h.baseSlope_spec t g).2
  exact orderOf_commensurating_rotation B (orderOf_pos_iff.mp hc) hn hB

theorem canonicalOrder_eq :
    canonicalOrder E Y = orderOf (h.baseCharacter t) := by
  have := h.compactSpace
  have := h.connectedSpace
  have := h.baseCharacter_finite t
  have hE := h.primary.1.dimension
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  apply canonicalOrder_eq_of_cover_coordinates (h.quotient t) (h.baseCharacter t)
    (EllipticCoordinates.shear j) (t.exists_shear_postcomp h.localDiffeomorph j)
  intro g u v z hd
  rw [← mul_one (h.baseCharacter t g : ℂ)]
  refine EllipticCoordinates.jacobian_shear j (g := fun x ↦ g • x) (h.fst_smul t g) ?_ u v z hd
  intro x
  rw [one_mul]
  exact h.snd_smul t g x

end IsPrimaryKodairaCover

end ComplexGeometry
