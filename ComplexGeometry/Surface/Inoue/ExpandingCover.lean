module

import ComplexGeometry.Surface.Inoue.Upper.Coefficient
import ComplexGeometry.Manifold.Canonical.Coordinates.OpenPower
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Compact quotients of the half-plane times a line

The assumptions describe the transformations. No Betti number,
vanishing property, or condition on curves is imposed.
-/

@[expose] public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- A quotient by a triangular affine group with expanding horizontal scale,
a horizontal period and controlled determinant. -/
def HasExpandingCover (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] : Prop :=
  ∃ (H : Subgroup UpperAffine) (p : InouePlane → Y), UpperAffine.Expanding H ∧
    IsQuotientCoveringMap p H ∧ IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p

namespace HasExpandingCover

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y]
  [ChartedSpace E Y] (h : HasExpandingCover E Y)

include h

theorem fundamentalGroup (y : Y) : Group.IsSolvable (FundamentalGroup Y y) ∧
    ¬ Group.IsVirtuallyNilpotent (FundamentalGroup Y y) := by
  obtain ⟨_, _, hg, hp, _⟩ := h
  exact hg.fundamentalGroup hp y

theorem connectedSpace : ConnectedSpace Y := by
  obtain ⟨_, _, _, hp, _⟩ := h
  exact hp.surjective.connectedSpace hp.continuous

variable [IsManifold 𝓘(ℂ, E) ∞ Y] [CompactSpace Y] (hE : finrank ℂ E = 2)

include hE

theorem canonicalPower_eq_bot {m : ℤ} (hm : m ≠ 0) : canonicalPower E Y m = ⊥ := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨j⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  obtain ⟨H, p, hg, hp, hd⟩ := h
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  obtain ⟨u, hu, hz, hi⟩ := exists_open_power_coeff hd j.toContinuousLinearEquiv
    (m := m) ⟨f, hf⟩
  have he (g : H) (x : InouePlane) :
      UpperAffine.det g.val ^ m * u (g • x).val = u x.val := by
    have hmap : Set.MapsTo g.val.affine.apply inoueDomain inoueDomain :=
      fun y hy ↦ (g • (⟨y, hy⟩ : InouePlane)).property
    have hk := hi g.val.affine.apply hmap g.val.affine.contDiff
      (fun _ ↦ hp.map_smul g) x
    rw [g.val.affine.jacobian_apply] at hk
    exact hk
  funext y
  obtain ⟨x, rfl⟩ := hp.surjective y
  exact (hz x).mp (hg.coeff_eq_zero hp hu he hm x)

variable [T2Space Y]

theorem kodairaDimension_eq_bot : kodairaDimension E Y = ⊥ := by
  have := h.connectedSpace
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  apply (kodairaDimension_eq_bot_iff E Y).mpr
  intro n hn
  exact (plurigenus_eq_zero_iff E Y n).mpr (h.canonicalPower_eq_bot hE (by omega))

theorem canonicalOrder_eq_zero : canonicalOrder E Y = 0 := by
  have := h.connectedSpace
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  by_contra hn
  have ht := (mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y : ℤ)).mpr (dvd_refl _)
  have hk := kodairaDimension_eq_zero_of_torsion E Y (Nat.pos_of_ne_zero hn) ht
  exact WithBot.coe_ne_bot (hk.symm.trans (h.kodairaDimension_eq_bot hE))

end HasExpandingCover

end ComplexGeometry
