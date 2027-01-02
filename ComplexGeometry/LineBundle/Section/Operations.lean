module

public import ComplexGeometry.LineBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Tensor products and integral powers of line bundles

The tensor product uses pairs of indices on the common refinement.
A section of a tensor product is allowed to have arbitrary local
coefficients subject to the transition rule.
-/

public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {κ : Type*} (K : LineCocycle E M κ)

/-- Common refinement and product multipliers. -/
@[expose] def tensor : LineCocycle E M (ι × κ) where
  domain i := L.domain i.1 ⊓ K.domain i.2
  indexAt x := (L.indexAt x, K.indexAt x)
  mem_domain x := ⟨L.mem_domain x, K.mem_domain x⟩
  factor i j x := L.factor i.1 j.1 x * K.factor i.2 j.2 x
  regular := by
    intro i j
    apply ((L.regular i.1 j.1).mono ?_).mul ((K.regular i.2 j.2).mono ?_)
    · intro x hx; exact ⟨hx.1.1, hx.2.1⟩
    · intro x hx; exact ⟨hx.1.2, hx.2.2⟩
  self := by
    intro i x hx
    rw [L.self i.1 x hx.1, K.self i.2 x hx.2, one_mul]
  comp := by
    intro i j k x hi hj hk
    rw [L.comp i.1 j.1 k.1 x hi.1 hj.1 hk.1,
      K.comp i.2 j.2 k.2 x hi.2 hj.2 hk.2]
    ring

/-- The tensor-product coefficient is the product of the two coefficients. -/
theorem tensor_coeff_mul (s t : M → ℂ) (i : ι) (j : κ) (x : M) :
    (L.tensor K).coeff (s * t) (i, j) x = L.coeff s i x * K.coeff t j x := by
  simp [coeff, tensor]
  ring

/-- The map on sections induced by tensoring, in the preferred frames. -/
@[expose] def tensorSections : L.sections →ₗ[ℂ] K.sections →ₗ[ℂ] (L.tensor K).sections where
  toFun s :=
    { toFun := fun t ↦ ⟨s.val * t.val, by
        apply (L.tensor K).mem_sections_iff.mpr
        intro ⟨i, j⟩
        have hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s.val i)
            (↑(L.domain i) ∩ ↑(K.domain j)) :=
          ((L.mem_sections_iff.mp s.property) i).mono inter_subset_left
        have ht : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (K.coeff t.val j)
            (↑(L.domain i) ∩ ↑(K.domain j)) :=
          ((K.mem_sections_iff.mp t.property) j).mono inter_subset_right
        apply (hs.mul ht).congr
        intro x hx
        exact (L.tensor_coeff_mul K s.val t.val i j x)
      ⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        simp [Pi.mul_apply, mul_add]
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext x
        simp [Pi.mul_apply, mul_left_comm]
    }
  map_add' := by
    intro a b
    ext t x
    simp [Pi.mul_apply, add_mul]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    funext x
    simp [Pi.mul_apply]

/-- Tensoring sections multiplies their preferred-frame values pointwise. -/
@[simp]
theorem tensorSections_apply (s : L.sections) (t : K.sections) (x : M) :
    (L.tensorSections K s t).val x = s.val x * t.val x := by
  rfl

/-- An integral tensor power. Negative degrees use the dual. -/
@[expose] def power (m : ℤ) : LineCocycle E M ι where
  domain := L.domain
  indexAt := L.indexAt
  mem_domain := L.mem_domain
  factor i j x := L.factor i j x ^ m
  regular := by
    intro i j
    cases m with
    | ofNat n => simpa using (L.regular i j).pow n
    | negSucc n =>
      simpa [zpow_negSucc] using ((L.regular i j).pow (n + 1)).inv₀
        (fun x hx ↦ pow_ne_zero _ (L.factor_ne_zero hx.1 hx.2))
  self := by
    intro i x hx
    simp [L.self i x hx]
  comp := by
    intro i j k x hi hj hk
    rw [L.comp i j k x hi hj hk, mul_zpow]

@[simp]
theorem power_zero_mem_iff {f : M → ℂ} :
    f ∈ (L.power 0).sections ↔ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
  rw [mem_sections_iff_at_index]
  have he : ∀ i, (L.power 0).coeff f i = f := by
    intro i
    funext x
    simp [coeff, power]
  simp only [he]
  rfl

@[simp]
theorem power_one : L.power 1 = L := by
  cases L
  simp [power]

theorem power_power (m n : ℤ) : (L.power m).power n = L.power (m * n) := by
  cases L
  simp [power, zpow_mul]

theorem mul_mem_power {m n : ℤ} {s t : M → ℂ} (hs : s ∈ (L.power m).sections)
    (ht : t ∈ (L.power n).sections) : s * t ∈ (L.power (m + n)).sections := by
  apply (L.power (m + n)).mem_sections_iff.mpr
  intro i
  apply (((L.power m).mem_sections_iff.mp hs i).mul ((L.power n).mem_sections_iff.mp ht i)).congr
  intro x hx
  have h := L.factor_ne_zero (L.mem_domain x) hx
  simp only [coeff, power, Pi.mul_apply, zpow_add₀ h]
  ring

theorem pow_mem_power {s : M → ℂ} (hs : s ∈ L.sections) (n : ℕ) :
    s ^ n ∈ (L.power n).sections := by
  apply (L.power n).mem_sections_iff.mpr
  intro i
  apply ((L.mem_sections_iff.mp hs i).pow n).congr
  intro x hx
  simp [coeff, power, Pi.pow_apply, mul_pow]

theorem zpow_mem_power {s : M → ℂ} (hs : s ∈ L.sections) (h : ∀ x, s x ≠ 0) (n : ℤ) :
    s ^ n ∈ (L.power n).sections := by
  cases n with
  | ofNat n =>
    have he : s ^ (Int.ofNat n) = s ^ n := by funext x; simp
    rw [he]
    exact L.pow_mem_power hs n
  | negSucc n =>
    have he : s ^ (Int.negSucc n) = (s ^ (n + 1))⁻¹ := by funext x; simp [zpow_negSucc]
    rw [he]
    apply (L.power (Int.negSucc n)).mem_sections_iff.mpr
    intro i
    have ht := L.pow_mem_power hs (n + 1)
    apply (((L.power (n + 1)).mem_sections_iff.mp ht i).inv₀
      (fun x hx ↦ ((L.power (n + 1)).coeff_eq_zero_iff _ hx).not.mpr (pow_ne_zero _ (h x)))).congr
    intro x hx
    simp [coeff, power, Pi.inv_apply, zpow_negSucc, mul_comm]
    left
    norm_cast

end ComplexGeometry.LineCocycle
