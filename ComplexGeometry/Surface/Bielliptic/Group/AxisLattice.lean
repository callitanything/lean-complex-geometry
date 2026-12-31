module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Period lattices for a quotient fibered by elliptic curves
-/

@[expose] public noncomputable section

open Module

namespace ComplexGeometry

variable (L : Submodule ℤ (ℂ × ℂ)) [DiscreteTopology L]

/-- Periods on the vertical complex line. -/
def verticalPeriods : Submodule ℤ ℂ := L.comap (LinearMap.inr ℤ ℂ ℂ)

instance discrete_verticalPeriods : DiscreteTopology (verticalPeriods L) := by
  let f : verticalPeriods L → L := fun z ↦ ⟨(0, z.val), z.property⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtypeVal
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : L ↦ z.val.2) h

theorem discrete_first_periods (B : Submodule ℤ ℂ) {m : ℕ} (hm : 0 < m)
    (h : ∀ z ∈ B, (m • z, (0 : ℂ)) ∈ L) : DiscreteTopology B := by
  let f : B → L := fun z ↦ ⟨(m • z.val, 0), h z.val z.property⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply Continuous.subtype_mk
    have hc : Continuous (fun z : B ↦ m • z.val) := by
      have hc' : Continuous (fun z : B ↦ (m : ℂ) * z.val) := by fun_prop
      simpa only [nsmul_eq_mul] using hc'
    exact hc.prodMk continuous_const
  · intro x y he
    apply Subtype.ext
    have hh := congrArg (fun z : L ↦ z.val.1) he
    change m • x.val = m • y.val at hh
    simp only [nsmul_eq_mul] at hh
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hm)) hh

variable [IsZLattice ℝ L]

private theorem span_target_of_surjective (T : (ℂ × ℂ) →ₗ[ℝ] ℂ)
    (hT : Function.Surjective T) (B : Submodule ℤ ℂ)
    (hB : ∀ x ∈ L, T x ∈ B) : Submodule.span ℝ (B : Set ℂ) = ⊤ := by
  apply top_unique
  intro y hy
  obtain ⟨x, rfl⟩ := hT y
  have hx : x ∈ Submodule.span ℝ (L : Set (ℂ × ℂ)) := by
    rw [IsZLattice.span_top (K := ℝ) (L := L)]
    trivial
  have hs : Submodule.span ℝ (L : Set (ℂ × ℂ)) ≤
      (Submodule.span ℝ (B : Set ℂ)).comap T := by
    apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.subset_span (hB z hz)
  exact hs hx

theorem full_verticalPeriods {c : ℂ} (hc : c ≠ 1)
    (h : ∀ x ∈ L, (x.1, c * x.2) ∈ L) : IsZLattice ℝ (verticalPeriods L) := by
  let T : (ℂ × ℂ) →ₗ[ℝ] ℂ :=
    (LinearMap.mulLeft ℝ (c - 1)).comp (LinearMap.snd ℝ ℂ ℂ)
  have hT : Function.Surjective T := by
    intro z
    refine ⟨(0, (c - 1)⁻¹ * z), ?_⟩
    change (c - 1) * ((c - 1)⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc), one_mul]
  constructor
  apply span_target_of_surjective L T hT
  intro x hx
  have hd := L.sub_mem (h x hx) hx
  change ((0 : ℂ), (c - 1) * x.2) ∈ L
  have he : (x.1, c * x.2) - x = ((0 : ℂ), (c - 1) * x.2) := by
    apply Prod.ext <;> simp [sub_mul]
  rw [he] at hd
  exact hd

theorem full_first_periods (B : Submodule ℤ ℂ) [DiscreteTopology B]
    (h : ∀ x ∈ L, x.1 ∈ B) : IsZLattice ℝ B := by
  constructor
  apply span_target_of_surjective L (LinearMap.fst ℝ ℂ ℂ)
  · intro z
    exact ⟨(z, 0), rfl⟩
  · exact h

end ComplexGeometry
