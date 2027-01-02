module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Real characters detected by an integer homomorphism
-/

public section

open Function

namespace ComplexGeometry

theorem rank_characters_eq_one_of_cyclic {G : Type*} [Group G] (p : G →* Multiplicative ℤ)
    (hp : ∃ g : G, p g ≠ 1)
    (h : ∀ χ : RealCharacters G, ∀ g : G, p g = 1 → χ (.ofMul g) = 0) :
    Cardinal.toENat (Module.rank ℝ (RealCharacters G)) = 1 := by
  classical
  obtain ⟨g, hg⟩ := hp
  let k : ℤ := (p g).toAdd
  have hk : k ≠ 0 := by
    intro hk
    apply hg
    exact Multiplicative.ext (by simpa [k] using hk)
  let e : RealCharacters G →ₗ[ℝ] ℝ :=
    { toFun := fun χ ↦ χ (.ofMul g)
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  have ezero (χ : RealCharacters G) (hχ : χ (.ofMul g) = 0) : χ = 0 := by
    ext x
    let l : ℤ := (p x).toAdd
    have hpz : p (x ^ k * (g ^ l)⁻¹) = 1 := by
      apply Multiplicative.ext
      simp [k, l, mul_comm]
    have hh := h χ (x ^ k * (g ^ l)⁻¹) hpz
    simp only [ofMul_mul, ofMul_zpow, ofMul_inv,
      map_add, map_neg, map_zsmul, hχ, smul_zero] at hh
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hh' : (k : ℝ) * χ (.ofMul x) = 0 := by simpa [zsmul_eq_mul] using hh
    exact (mul_eq_zero.mp hh').resolve_left hkR
  have heinj : Injective e := by
    intro χ ψ he
    have hh : e (χ - ψ) = 0 := by rw [map_sub, he, sub_self]
    have hzero := ezero (χ - ψ) hh
    exact sub_eq_zero.mp hzero
  let φ : RealCharacters G := (Int.castAddHom ℝ).comp p.toAdditive
  have hφ : φ (.ofMul g) = (k : ℝ) := rfl
  have hks : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hesurj : Surjective e := by
    intro r
    refine ⟨(r / k) • φ, ?_⟩
    change (r / k) * φ (.ofMul g) = r
    rw [hφ, div_mul_cancel₀ _ hks]
  let E := LinearEquiv.ofBijective e ⟨heinj, hesurj⟩
  have hr : Module.finrank ℝ (RealCharacters G) = 1 := by rw [E.finrank_eq, Module.finrank_self]
  simp [Module.rank_eq_one_iff_finrank_eq_one.mpr hr]

end ComplexGeometry
