module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A real character detecting a cyclic subgroup of finite index
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [Group G] {g : G}

private theorem character_zpowers_injective
    (χ : G →* Multiplicative ℝ) (hg : χ g ≠ 1) :
    Injective (fun n : ℤ ↦ χ (g ^ n)) := by
  have hnon : Multiplicative.toAdd (χ g) ≠ 0 := by
    intro h
    apply hg
    exact Multiplicative.toAdd.injective (by simpa using h)
  intro i j hij
  have hreal := congrArg Multiplicative.toAdd hij
  simp only [map_zpow] at hreal
  change (i • Multiplicative.toAdd (χ g) : ℝ) = j • Multiplicative.toAdd (χ g) at hreal
  simp only [zsmul_eq_mul] at hreal
  have hcast : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ hnon hreal
  exact_mod_cast hcast

/-- A nonzero real character on the finite-index cyclic subgroup turns
the whole group into an extension of the integers by a finite kernel. -/
theorem exists_surjective_int_of_finiteIndex_zpowers
    (hi : (Subgroup.zpowers g).FiniteIndex)
    (χ : G →* Multiplicative ℝ) (hg : χ g ≠ 1) :
    ∃ f : G →* Multiplicative ℤ, Surjective f ∧ Finite f.ker ∧
      ∀ x, f x = 1 ↔ χ x = 1 := by
  classical
  let : (Subgroup.zpowers g).FiniteIndex := hi
  let N := (Subgroup.zpowers g).index.factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hmem (x : G) : x ^ N ∈ Subgroup.zpowers g :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero _
      (fun _ hn hle ↦ Nat.dvd_factorial hn hle)
  have hex (x : G) : ∃ k : ℤ, χ (g ^ k) = χ (x ^ N) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hmem x)
    exact ⟨k, congrArg χ hk⟩
  let t (x : G) : ℤ := Classical.choose (hex x)
  have ht (x : G) : χ (g ^ t x) = χ (x ^ N) := Classical.choose_spec (hex x)
  have ht1 : t 1 = 0 := by
    apply character_zpowers_injective χ hg
    simpa using ht 1
  have htmul (x y : G) : t (x * y) = t x + t y := by
    apply character_zpowers_injective χ hg
    change χ (g ^ t (x * y)) = χ (g ^ (t x + t y))
    rw [ht, map_pow, map_mul, mul_pow, ← map_pow, ← map_pow, ← ht x, ← ht y]
    simp only [map_zpow, zpow_add, map_mul]
  let f₀ : G →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (t x)
      map_one' := by simpa using congrArg Multiplicative.ofAdd ht1
      map_mul' := by intro x y; simpa using congrArg Multiplicative.ofAdd (htmul x y) }
  have ht_zero (x : G) : t x = 0 ↔ χ x = 1 := by
    constructor
    · intro hx
      have hpow : χ x ^ N = 1 := by simpa [hx] using (ht x).symm
      have hreal := congrArg Multiplicative.toAdd hpow
      change (N • Multiplicative.toAdd (χ x) : ℝ) = 0 at hreal
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp only [nsmul_eq_mul] at hreal
      have hz : Multiplicative.toAdd (χ x) = 0 := (mul_eq_zero.mp hreal).resolve_left hn
      exact Multiplicative.toAdd.injective (by simpa using hz)
    · intro hx
      apply character_zpowers_injective χ hg
      simpa [hx] using ht x
  have hfn : f₀ g ≠ 1 := by
    intro h
    apply hg
    apply (ht_zero g).mp
    have := congrArg Multiplicative.toAdd h
    exact this
  let : IsCyclic f₀.range := Subgroup.isCyclic _
  let : Nontrivial f₀.range := ⟨⟨⟨f₀ g, ⟨g, rfl⟩⟩, 1, by
    intro he
    exact hfn (congrArg Subtype.val he)⟩⟩
  let e : f₀.range ≃* Multiplicative ℤ := (intCyclicMulEquiv (G := f₀.range)).symm
  let f : G →* Multiplicative ℤ := e.toMonoidHom.comp f₀.rangeRestrict
  have hker (x : G) : f x = 1 ↔ χ x = 1 := by
    change e (f₀.rangeRestrict x) = 1 ↔ χ x = 1
    rw [← map_one e, e.injective.eq_iff]
    have hfzero : f₀ x = 1 ↔ χ x = 1 := by
      change t x = 0 ↔ χ x = 1
      exact ht_zero x
    constructor
    · intro hx
      apply hfzero.mp
      exact congrArg Subtype.val hx
    · intro hx
      apply Subtype.ext
      exact hfzero.mpr hx
  have hsurj : Surjective f := e.surjective.comp f₀.rangeRestrict_surjective
  have hfinite : Finite f.ker := by
    let q : f.ker → G ⧸ Subgroup.zpowers g := fun x ↦ QuotientGroup.mk x.val
    apply Finite.of_injective q
    intro x y hxy
    have hxy' : (x : G)⁻¹ * y ∈ Subgroup.zpowers g := QuotientGroup.eq.mp hxy
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxy'
    have hχx : χ x.val = 1 := (hker x.val).mp x.property
    have hχy : χ y.val = 1 := (hker y.val).mp y.property
    have hχ : χ (g ^ k) = χ (g ^ (0 : ℤ)) := by
      rw [hk]
      simp [hχx, hχy]
    have hk0 : k = 0 := character_zpowers_injective χ hg hχ
    have hxy1 : (x : G)⁻¹ * y = 1 := by simpa [hk0] using hk.symm
    apply Subtype.ext
    exact inv_mul_eq_one.mp hxy1
  exact ⟨f, hsurj, hfinite, hker⟩

/-- Some positive power of the generator is central. -/
theorem exists_pow_central_of_finiteIndex_zpowers
    (hi : (Subgroup.zpowers g).FiniteIndex)
    (χ : G →* Multiplicative ℝ) (hg : χ g ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : G, x * g ^ n = g ^ n * x := by
  let : (Subgroup.zpowers g).FiniteIndex := hi
  let N := (Subgroup.zpowers g).index.factorial
  refine ⟨N, Nat.factorial_pos _, ?_⟩
  intro x
  have hin : (x * g * x⁻¹) ^ N ∈ Subgroup.zpowers g :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero _
      (fun _ hn hle ↦ Nat.dvd_factorial hn hle)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hin
  have hconj : (x * g * x⁻¹) ^ N = x * g ^ N * x⁻¹ := by
    induction N with
    | zero => simp
    | succ n ih => simp only [pow_succ, ih]; simp [mul_assoc]
  have hk' : g ^ k = x * g ^ N * x⁻¹ := hk.trans hconj
  have hχ := congrArg χ hk'
  have hχ' : χ (g ^ k) = χ (g ^ (N : ℤ)) := by
    simpa [map_mul, mul_comm, mul_left_comm, mul_assoc] using hχ
  have heq : k = N := character_zpowers_injective χ hg hχ'
  have hcentral : g ^ N = x * g ^ N * x⁻¹ := by
    simpa [heq] using hk'
  calc
    x * g ^ N = (x * g ^ N * x⁻¹) * x := by simp [mul_assoc]
    _ = g ^ N * x := by rw [← hcentral]

end ComplexGeometry
