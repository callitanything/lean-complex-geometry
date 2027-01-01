module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lefschetz operators on graded vector spaces

Let `L` raise the degree of a graded complex vector space by two and let `Λ` lower it by two, with
`ΛL - LΛ = n - k` in degree `k`. Then `L ^ r` is injective in degree `k` if `k + r ≤ n`. If
moreover the degrees above `2 * n` are zero and the powers `L ^ (n - k)` are bijective, then the
space of degree `k ≤ n` is the direct sum of the images of the primitive parts.
-/

@[expose] public section
noncomputable section

namespace ComplexGeometry.Lefschetz

variable {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]

/-- The iterates of an operator of degree two. -/
def iterate (L : ∀ k, V k →ₗ[ℂ] V (k + 2)) (k : ℕ) : (r : ℕ) → V k →ₗ[ℂ] V (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => L (k + 2 * r) ∘ₗ iterate L k r

/-- The composite `LΛ` in degree `k`, which is zero in degrees zero and one. -/
def raiseLower (L : ∀ k, V k →ₗ[ℂ] V (k + 2)) (l : ∀ k, V (k + 2) →ₗ[ℂ] V k) :
    (k : ℕ) → V k →ₗ[ℂ] V k
  | 0 => 0
  | 1 => 0
  | k + 2 => L k ∘ₗ l k

variable {L : ∀ k, V k →ₗ[ℂ] V (k + 2)} {l : ∀ k, V (k + 2) →ₗ[ℂ] V k} {n : ℕ}

theorem iterate_succ (k r : ℕ) (x : V k) : iterate L k (r + 1) x = L _ (iterate L k r x) := rfl

theorem iterate_raise_heq (k r : ℕ) (x : V k) :
    HEq (iterate L (k + 2) r (L k x)) (iterate L k (r + 1) x) := by
  have hL {a b : ℕ} (h : a = b) {x : V a} {y : V b} (hx : HEq x y) : HEq (L a x) (L b y) := by
    subst h
    rw [eq_of_heq hx]
  induction r with
  | zero => rfl
  | succ r ih => exact hL (by omega) ih

theorem iterate_raise_eq_zero {k r : ℕ} {x : V k} :
    iterate L (k + 2) r (L k x) = 0 ↔ iterate L k (r + 1) x = 0 := by
  have h {a b : ℕ} (h : a = b) {x : V a} {y : V b} (hx : HEq x y) : x = 0 ↔ y = 0 := by
    subst h
    rw [eq_of_heq hx]
  exact h (by omega) (iterate_raise_heq k r x)

/-- The operator `Λ` on an iterate of `L`. -/
theorem lower_iterate (h : ∀ k (x : V k), l k (L k x) = raiseLower L l k x + ((n : ℂ) - k) • x)
    (k r : ℕ) (x : V k) : l (k + 2 * r) (iterate L k (r + 1) x) =
      iterate L k r (raiseLower L l k x + (((r : ℂ) + 1) * (n - k - r)) • x) := by
  induction r with
  | zero =>
    refine (h k x).trans ?_
    simp [iterate]
  | succ r ih =>
    refine (h (k + 2 * r + 2) (iterate L k (r + 1) x)).trans ?_
    refine (congrArg (fun y ↦ L (k + 2 * r) y + ((n : ℂ) - (k + 2 * r + 2 : ℕ)) •
      iterate L k (r + 1) x) ih).trans ?_
    rw [← iterate_succ, map_add, map_add, map_smul, map_smul]
    refine (add_assoc _ _ _).trans (congrArg _ ((add_smul _ _ _).symm.trans
      (congrArg (· • iterate L k (r + 1) x) ?_)))
    push_cast
    ring

/-- **Injectivity of the iterates of `L`** below the middle degree. -/
theorem iterate_injective
    (h : ∀ k (x : V k), l k (L k x) = raiseLower L l k x + ((n : ℂ) - k) • x) :
    ∀ k r : ℕ, k + r ≤ n → Function.Injective (iterate L k r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro r
  induction r with
  | zero => exact fun _ _ _ x ↦ x
  | succ r ihr =>
    intro hr
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have h₁ := lower_iterate h k r x
    rw [hx, map_zero] at h₁
    have h₂ := (injective_iff_map_eq_zero _).mp (ihr (by omega)) _ h₁.symm
    have hc : ((r : ℂ) + 1) * (n - k - r) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast r.succ_ne_zero) ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      push_cast
      intro h₀
      have : ((m + 1 : ℕ) : ℂ) = 0 := by
        push_cast
        linear_combination h₀
      exact absurd (Nat.cast_eq_zero.mp this) (by omega)
    rcases k with _ | _ | k
    · exact (smul_eq_zero.mp ((zero_add _).symm.trans h₂)).resolve_left hc
    · exact (smul_eq_zero.mp ((zero_add _).symm.trans h₂)).resolve_left hc
    · set c := ((r : ℂ) + 1) * (n - (k + 2 : ℕ) - r)
      have h₃ : x = L k (-c⁻¹ • l k x) := by
        have : c • x = -L k (l k x) := eq_neg_of_add_eq_zero_right h₂
        rw [map_smul, neg_smul, ← smul_neg, ← this, inv_smul_smul₀ hc]
      rw [h₃] at hx ⊢
      rw [(injective_iff_map_eq_zero _).mp (ihk k (by omega) (r + 2) (by omega)) _
        (iterate_raise_eq_zero.mp hx), map_zero]

/-- The kernel of `L ^ (n - k + 1)`, the primitive part in degree `k ≤ n`. -/
def primitive (L : ∀ k, V k →ₗ[ℂ] V (k + 2)) (n k : ℕ) : Submodule ℂ (V k) :=
  LinearMap.ker (iterate L k (n - k + 1))

/-- The image of the primitive part of degree `k - 2 * i` under `L ^ i`, and zero if `2 * i > k`. -/
def primitivePiece (L : ∀ k, V k →ₗ[ℂ] V (k + 2)) (n : ℕ) : (k i : ℕ) → Submodule ℂ (V k)
  | k, 0 => primitive L n k
  | 0, _ + 1 => ⊥
  | 1, _ + 1 => ⊥
  | k + 2, i + 1 => (primitivePiece L n k i).map (L k)

theorem primitivePiece_add (k i : ℕ) :
    primitivePiece L n (k + 2 * i) i = (primitive L n k).map (iterate L k i) := by
  induction i with
  | zero =>
    rw [iterate, Submodule.map_id]
    rcases k with _ | _ | k <;> rfl
  | succ i ih =>
    refine (congrArg (Submodule.map (L (k + 2 * i))) ih).trans ?_
    exact (Submodule.map_comp (iterate L k i) (L (k + 2 * i)) (primitive L n k)).symm

theorem primitivePiece_eq_bot : ∀ {k i : ℕ}, k < 2 * i → primitivePiece L n k i = ⊥
  | _, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | 1, _ + 1, _ => rfl
  | k + 2, i + 1, h => by
    rw [primitivePiece, primitivePiece_eq_bot (k := k) (i := i) (by omega), Submodule.map_bot]

theorem bijective_iterate_raise (hb : ∀ k ≤ n, Function.Bijective (iterate L k (n - k))) {k m : ℕ}
    (hk : k + 2 + m = n) : Function.Bijective (iterate L (k + 2) (m + 1) ∘ₗ L k) := by
  subst hk
  have hs {a b : ℕ} (h : a = b) {f : V k →ₗ[ℂ] V a} {f' : V k →ₗ[ℂ] V b}
      (hf : ∀ x, HEq (f x) (f' x)) (hb : Function.Bijective f') : Function.Bijective f := by
    subst h
    rwa [show f = f' from LinearMap.ext fun x ↦ eq_of_heq (hf x)]
  have h₁ := hb k (by omega)
  rw [show k + 2 + m - k = m + 1 + 1 by omega] at h₁
  exact hs (by omega) (iterate_raise_heq k (m + 1)) h₁

/-- **The first step of the primitive decomposition.** If the iterates `L ^ (n - k)` are bijective,
then every element of degree `k + 2 ≤ n` is the sum of a primitive element and an element of the
image of `L`, and the sum is direct. -/
theorem isCompl_primitive (hb : ∀ k ≤ n, Function.Bijective (iterate L k (n - k))) {k : ℕ}
    (hk : k + 2 ≤ n) : IsCompl (primitive L n (k + 2)) (LinearMap.range (L k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := bijective_iterate_raise hb (k := k) (m := m) rfl
  have hp : primitive L (k + 2 + m) (k + 2) = LinearMap.ker (iterate L (k + 2) (m + 1)) := by
    rw [primitive, Nat.add_sub_cancel_left]
  rw [hp]
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · rintro _ ⟨h₁, z, rfl⟩
    have h₂ : z = 0 := h.injective ((LinearMap.mem_ker.mp h₁).trans (map_zero _).symm)
    rw [h₂, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨z, hz⟩ := h.surjective (iterate L (k + 2) (m + 1) x)
    refine Submodule.mem_sup.mpr ⟨x - L k z, ?_, L k z, ⟨z, rfl⟩, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hz.symm

/-- **The primitive decomposition** in degree `k ≤ n`, if the degrees above `2 * n` are zero. -/
theorem isInternal_primitivePiece (hb : ∀ k ≤ n, Function.Bijective (iterate L k (n - k)))
    (hv : ∀ k, 2 * n < k → Subsingleton (V k)) :
    ∀ k ≤ n, DirectSum.IsInternal (primitivePiece L n k) := by
  have base (k : ℕ) (hk : k ≤ n) (hk' : k < 2) : DirectSum.IsInternal (primitivePiece L n k) := by
    have h₀ : primitivePiece L n k 0 = ⊤ := by
      have := hv (k + 2 * (n - k + 1)) (by omega)
      have h : primitive L n k = ⊤ := LinearMap.ker_eq_top.mpr
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      rcases k with _ | _ | k
      · exact h
      · exact h
      · omega
    have h₁ (i : ℕ) (hi : i ≠ 0) : primitivePiece L n k i = ⊥ := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rcases k with _ | _ | k
      · rfl
      · rfl
      · omega
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i ↦ ?_, eq_top_iff.mpr (h₀.symm.le.trans (le_iSup _ 0))⟩
    by_cases hi : i = 0
    · refine Disjoint.mono_right (iSup₂_le fun j hj ↦ ?_) disjoint_bot_right
      exact (h₁ j (by omega)).le
    · rw [h₁ i hi]
      exact disjoint_bot_left
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | _ | k
  · exact base 0 hk (by omega)
  · exact base 1 hk (by omega)
  obtain ⟨hi, ht⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (ih k (by omega) (by omega))
  have hc := isCompl_primitive hb hk
  have hL : Function.Injective (L k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    exact Function.Injective.of_comp (f := iterate L (k + 2) (m + 1))
      (bijective_iterate_raise hb hm.symm).injective
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hr (i : ℕ) : primitivePiece L n (k + 2) (i + 1) ≤ LinearMap.range (L k) :=
    LinearMap.map_le_range
  refine ⟨fun i ↦ ?_, eq_top_iff.mpr ?_⟩
  · rcases i with _ | i
    · refine hc.disjoint.mono_right (iSup₂_le fun j hj ↦ ?_)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      exact hr j
    · refine disjoint_iff_inf_le.mpr ?_
      rintro _ ⟨⟨x, hx, rfl⟩, h⟩
      have hle : ⨆ j, ⨆ (_ : j ≠ i + 1), primitivePiece L n (k + 2) j ≤
          primitive L n (k + 2) ⊔ (⨆ j, ⨆ (_ : j ≠ i), primitivePiece L n k j).map (L k) := by
        refine iSup₂_le fun j hj ↦ ?_
        rcases j with _ | j
        · exact le_sup_left
        · refine le_sup_of_le_right (Submodule.map_mono ?_)
          exact le_iSup₂_of_le (f := fun j (_ : j ≠ i) ↦ primitivePiece L n k j) j
            (fun h ↦ hj (congrArg (· + 1) h)) le_rfl
      obtain ⟨p, hp, _, ⟨y, hy, rfl⟩, hs⟩ := Submodule.mem_sup.mp (hle h)
      have h₀ : p = 0 := by
        refine (Submodule.disjoint_def.mp hc.disjoint) p hp ⟨x - y, ?_⟩
        rw [map_sub, ← hs, add_sub_cancel_right]
      rw [h₀, zero_add] at hs
      obtain rfl := hL hs
      have h₂ : y = 0 := (Submodule.disjoint_def.mp (hi i)) y hx hy
      rw [h₂, map_zero]
      exact Submodule.zero_mem _
  · rw [← hc.sup_eq_top, LinearMap.range_eq_map, ← ht, Submodule.map_iSup]
    exact sup_le (le_iSup (primitivePiece L n (k + 2)) 0)
      (iSup_le fun i ↦ le_iSup (primitivePiece L n (k + 2)) (i + 1))

end ComplexGeometry.Lefschetz
