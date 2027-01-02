module

import ComplexGeometry.Manifold.Canonical.Descent.ContractingCover
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import TauCeti.Geometry.Manifold.Instances.HopfManifold
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# Plurigenera of scalar Hopf manifolds

These are actual complex quotients of the punctured vector space by scalar multiplication.
The generator may be expanding, in which case its inverse gives the contraction.
-/

public section

open Function Set Module TauCeti Metric
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Scalar multiplication of norm smaller than one satisfies the dynamical
contraction hypothesis in any complex normed space. -/
theorem shrinksUnitBall_smul {a : ℂ} (ha : ‖a‖ < 1) :
    ShrinksUnitBall (fun x : E ↦ a • x) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha
  refine ⟨n, ?_⟩
  rw [smul_iterate]
  intro x hx
  apply mem_ball_zero_iff.mpr
  rw [norm_smul, norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n)
    (mem_closedBall_zero_iff.mp hx)).trans_lt hn

local instance [FiniteDimensional ℂ E] : ProperSpace E := FiniteDimensional.proper ℂ E

variable [Nontrivial E] [FiniteDimensional ℂ E] (c : ℂˣ) [Fact (‖(c : ℂ)‖ ≠ 1)]

theorem hasPuncturedCover_hopfManifold :
    HasPuncturedCover E (HopfManifold E c) :=
  ⟨HopfManifold.mk E c,
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Subgroup.zpowers c) (E := {v : E // v ≠ 0})).isCoveringMap,
    HopfManifold.mk_surjective, HopfManifold.isLocalDiffeomorph_mk⟩

/-- No positive power of the canonical bundle on a scalar Hopf manifold
of complex dimension at least two has a nonzero section. -/
theorem canonicalPower_eq_bot_hopfManifold (hd : 2 ≤ finrank ℂ E)
    {m : ℕ} (hm : 0 < m) : canonicalPower E (HopfManifold E c) (m : ℤ) = ⊥ := by
  obtain ⟨π, hπ, hsurj, hmk⟩ := exists_punctured_projection
    (HopfManifold.isLocalDiffeomorph_mk (E := E) (c := c)) HopfManifold.mk_surjective
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ‖((c ^ k : ℂˣ) : ℂ)‖ < 1 := by
    rcases lt_or_gt_of_ne (Fact.out : ‖(c : ℂ)‖ ≠ 1) with h | h
    · exact ⟨1, by simpa using h⟩
    · refine ⟨-1, ?_⟩
      rw [zpow_neg, zpow_one, Units.val_inv_eq_inv_val, norm_inv]
      exact inv_lt_one_of_one_lt₀ h
  let a : ℂ := (c ^ k : ℂˣ)
  have ha : a ≠ 0 := (c ^ k).ne_zero
  apply canonicalPower_eq_bot_of_contracting_cover hd hπ hsurj
    (A := fun x ↦ a • x) (differentiable_id.const_smul a) _
    (shrinksUnitBall_smul hk) _ hm
  · intro x hx
    exact mem_compl_singleton_iff.mpr (smul_ne_zero ha (mem_compl_singleton_iff.mp hx))
  · intro x hx
    let v : {v : E // v ≠ 0} := ⟨x, hx⟩
    exact (hmk (c ^ k • v)).trans ((HopfManifold.mk_zpow_smul k v).trans (hmk v).symm)

/-- The dilation by two on the punctured complex two-space,
as a concrete instance of the quotient theorem. -/
theorem canonicalPower_eq_bot_hopfSurface {m : ℕ} (hm : 0 < m) :
    canonicalPower (EuclideanSpace ℂ (Fin 2)) HopfSurface (m : ℤ) = ⊥ :=
  canonicalPower_eq_bot_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero)
    (by simp) hm

/-- On the compact connected quotient the constant term has dimension one. -/
theorem finrank_canonicalPower_zero_hopfManifold :
    finrank ℂ (canonicalPower E (HopfManifold E c) 0) = 1 :=
  finrank_canonicalPower_of_frame (AddSubgroup.zero_mem _)

/-- The canonical bundle has infinite order. -/
theorem canonicalOrder_hopfManifold (hd : 2 ≤ finrank ℂ E) :
    canonicalOrder E (HopfManifold E c) = 0 := by
  by_contra hn
  let d := canonicalOrder E (HopfManifold E c)
  have hmem := (mem_trivialDegrees_iff_order_dvd E (HopfManifold E c) (d : ℤ)).mpr
    (dvd_refl _)
  obtain ⟨f, hf, h⟩ := mem_trivialDegrees_iff.mp hmem
  rw [canonicalPower_eq_bot_hopfManifold c hd (Nat.pos_of_ne_zero hn)] at hf
  obtain ⟨x⟩ := (inferInstance : Nonempty (HopfManifold E c))
  exact h x (congrFun (show f = 0 from hf) x)

theorem kodairaDimension_hopfManifold (hd : 2 ≤ finrank ℂ E) :
    kodairaDimension E (HopfManifold E c) = ⊥ := by
  apply (kodairaDimension_eq_bot_iff E _).mpr
  intro m hm
  exact (plurigenus_eq_zero_iff E _ _).mpr (canonicalPower_eq_bot_hopfManifold c hd hm)

theorem kodairaDimension_hopfSurface :
    kodairaDimension (EuclideanSpace ℂ (Fin 2)) HopfSurface = ⊥ :=
  kodairaDimension_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp)

end ComplexGeometry
