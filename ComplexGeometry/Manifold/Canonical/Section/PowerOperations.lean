module

public import ComplexGeometry.Manifold.Canonical.Section.Power

/-!
# Products, duals and trivial powers

A power of the canonical bundle is holomorphically trivial exactly when it has a
global frame, i.e. a holomorphic section with no zero. Trivial degrees form an
additive subgroup of the integers.
-/

public noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {m n : ℤ} {f g : M → ℂ}

theorem mem_canonicalPower_iff : f ∈ canonicalPower E M m ↔
    ∀ p, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m f p) (chartAt E p).source :=
  Iff.rfl

theorem one_mem_canonicalPower : (1 : M → ℂ) ∈ canonicalPower E M 0 := by
  intro p
  unfold powerCoeff
  simp only [zpow_zero, one_mul, Pi.one_apply]
  exact contMDiffOn_const

theorem mul_mem_canonicalPower (hf : f ∈ canonicalPower E M m)
    (hg : g ∈ canonicalPower E M n) : f * g ∈ canonicalPower E M (m + n) := by
  intro p
  apply ((mem_canonicalPower_iff.mp hf p).mul (mem_canonicalPower_iff.mp hg p)).congr
  intro x hx
  have h := transition_ne_zero (mem_chart_source E x) hx
  simp only [powerCoeff, Pi.mul_apply, zpow_add₀ h]
  ac_rfl

theorem pow_mem_canonicalPower (hf : f ∈ canonicalPower E M m) (k : ℕ) :
    f ^ k ∈ canonicalPower E M (m * (k : ℤ)) := by
  intro p
  apply ((mem_canonicalPower_iff.mp hf p).pow k).congr
  intro x _
  simp only [powerCoeff, Pi.pow_apply, zpow_mul, zpow_natCast, mul_pow]

theorem inv_mem_canonicalPower (hf : f ∈ canonicalPower E M m) (h : ∀ x, f x ≠ 0) :
    f⁻¹ ∈ canonicalPower E M (-m) := by
  intro p
  apply ((mem_canonicalPower_iff.mp hf p).inv₀
    (fun x hx ↦ (powerCoeff_eq_zero_iff m f hx).not.mpr (h x))).congr
  intro x _
  simp only [powerCoeff, Pi.inv_apply, zpow_neg, mul_inv]

/-- An integral power of a frame, including a power of the dual frame. -/
theorem zpow_mem_canonicalPower {v : M → ℂ} {m : ℤ}
    (hv : v ∈ canonicalPower E M m) (hv₀ : ∀ x, v x ≠ 0) (k : ℤ) :
    v ^ k ∈ canonicalPower E M (m * k) := by
  cases k with
  | ofNat k =>
    have he : v ^ (Int.ofNat k) = v ^ k := by funext x; simp
    rw [he]
    exact pow_mem_canonicalPower hv k
  | negSucc k =>
    have he : v ^ (Int.negSucc k) = (v ^ (k + 1))⁻¹ := by funext x; simp [zpow_negSucc]
    rw [he, Int.negSucc_eq, mul_neg]
    exact inv_mem_canonicalPower (pow_mem_canonicalPower hv (k + 1))
      (fun x ↦ pow_ne_zero _ (hv₀ x))

/-- Degrees in which there is a holomorphic frame. This is defined on all complex
manifolds, regardless of compactness or the existence of positive trivial powers. -/
def trivialDegrees (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] : AddSubgroup ℤ where
  carrier := {m | ∃ f ∈ canonicalPower E M m, ∀ x, f x ≠ 0}
  zero_mem' := ⟨1, one_mem_canonicalPower, fun _ ↦ one_ne_zero⟩
  add_mem' := by
    rintro m n ⟨f, hf, h⟩ ⟨g, hg, h'⟩
    exact ⟨f * g, mul_mem_canonicalPower hf hg, fun x ↦ mul_ne_zero (h x) (h' x)⟩
  neg_mem' := by
    rintro m ⟨f, hf, h⟩
    exact ⟨f⁻¹, inv_mem_canonicalPower hf h, fun x ↦ inv_ne_zero (h x)⟩

theorem mem_trivialDegrees_iff : m ∈ trivialDegrees E M ↔
    ∃ f ∈ canonicalPower E M m, ∀ x, f x ≠ 0 :=
  Iff.rfl

theorem mem_trivialDegrees_of_dvd (hm : m ∈ trivialDegrees E M) (hd : m ∣ n) :
    n ∈ trivialDegrees E M := by
  obtain ⟨k, rfl⟩ := hd
  simpa [zsmul_eq_mul, mul_comm k] using (trivialDegrees E M).zsmul_mem hm k

end ComplexGeometry
