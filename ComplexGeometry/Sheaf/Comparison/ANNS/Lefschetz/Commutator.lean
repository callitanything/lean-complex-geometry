module

public import ANNS.ChapterIII.MetricLefschetz
public import ANNS.ChapterIII.LefschetzCount
public import ANNS.ChapterIII.RealAlternatingExpansion
public import ANNS.ChapterIII.FrameOneOne
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Wedge
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Fiber

/-!
# The Lefschetz commutator of a Hermitian metric

Let `L` be the exterior product with the form `ω = i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ` of a positive definite
matrix `a`, and let `Λ` be its adjoint for the inner product that the metric induces on complex
exterior forms (`lower_adjoint` in the vendored library). On forms of type `(p, q)` in dimension
`n` the commutator `ΛL - LΛ` is multiplication by `n - p - q`. For `a = 1/2`, that is, half the
identity matrix, the real coordinate covectors `dxⱼ` and `dyⱼ` are orthonormal and `ω = ∑ dxⱼ ∧
dyⱼ`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.Lefschetz
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexTangent ExteriorAlgebra
open ANNS.ChapterIII.Bidegree.Frame
open scoped ComplexOrder Matrix TensorProduct

variable {n p q : ℕ} {A : Mat n} {v w : Alg n}

/-- **The Lefschetz commutator** on forms of type `(p, q)`, for every Hermitian metric. -/
theorem commutator (ha : A.PosDef) (hv : ofType p q v) :
    lower A (wedgeOp A v) - wedgeOp A (lower A v) = ((n : ℂ) - p - q) • v := by
  obtain ⟨B, hb, e⟩ := formula_97 ha
  apply back_injective hb
  rw [map_sub, normal_lower e, normal_L e, normal_L e, normal_lower e, Λ_L (back_type B hv),
    map_smul]

/-- The matrix for which the real coordinate covectors are orthonormal. -/
def standard (n : ℕ) : Mat n := (1 / 2 : ℂ) • 1

theorem standard_posDef (n : ℕ) : (standard n).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

private theorem append_addNat (u v : H n) (i : Fin n) :
    Fin.append u v (i.addNat n) = v i := by
  have h : i.addNat n = Fin.natAdd n i := Fin.ext (by simp [add_comm])
  rw [h, Fin.append_right]

theorem gram_ι (x y : Letters n) : gram (ι ℂ x) (ι ℂ y) = ∑ i, x i * star (y i) := by
  have hx (x : Letters n) : ι ℂ x = ∑ i, x i • blade ({i} : Idx n) := by
    simp only [blade_letter]
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = x i • ι ℂ (OneOne.e i)
    rw [← map_smul]
    congr 1
    ext j
    simp [OneOne.e, Pi.single_apply]
  let G (w : Alg n) : Alg n →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ gram v w
      map_add' := fun u v ↦ gram_add u v w
      map_smul' := fun c v ↦ gram_smul c v w }
  have hc (z : Letters n) (i : Fin (n + n)) : gram (ι ℂ z) (blade ({i} : Idx n)) = z i := by
    change G _ _ = _
    rw [hx z, map_sum]
    simp only [map_smul]
    simp [G, gram_basis, Finset.singleton_inj]
  change G _ _ = _
  rw [hx x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  change x i • FiberHodge.gram (blade {i}) (ι ℂ y) = _
  rw [gram_symm, hc]
  rfl

theorem back_standard (x : Letters n) : back ((standard n)ᵀ)⁻¹ (ι ℂ x) = (2 : ℂ) • ι ℂ x := by
  have h : ((standard n)ᵀ)⁻¹ = (2 : ℂ) • (1 : Mat n) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [standard, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    norm_num
  rw [h, back, ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [cotangent, letter, splitHol, splitAnti]
  · have hm : ((2 : ℂ) • (1 : Mat n)).map (starRingEnd ℂ) = (2 : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Complex.conj_ofNat]
    simp only [cotangent, hm]
    simp [letter, splitHol, splitAnti, append_addNat]

/-- The real coordinate covectors `dxⱼ` and `dyⱼ` are orthonormal. -/
theorem standard_orthonormal (i j : Fin (n * 2)) :
    metricGram (standard n) (ι ℂ (letters n i)) (ι ℂ (letters n j)) = if i = j then 1 else 0 := by
  rw [metricGram, back_standard, gram_smul, gram_ι, Fin.sum_univ_add]
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Frame.letters, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rcases eq_or_ne a c with rfl | h
  · fin_cases b <;> fin_cases d <;>
      simp [realLetter, imagLetter, letter, OneOne.e, Pi.single_apply, append_addNat] <;>
      ring_nf
    rw [Complex.I_sq, neg_neg]
  · fin_cases b <;> fin_cases d <;>
      simp [realLetter, imagLetter, letter, OneOne.e, Pi.single_apply, h, h.symm, append_addNat]

/-- The fundamental form is `∑ dxⱼ ∧ dyⱼ`. -/
theorem standard_form (u v : H n) : realize 2 (ppForm singleRow (standard n)) ![u, v] =
    ∑ j, (((u j).re * (v j).im - (v j).re * (u j).im : ℝ) : ℂ) := by
  have h : realize 2 (ppForm singleRow (standard n)) =
      ∑ j, ((1 / 2 : ℂ) * Complex.I) • NormalCoordinates.basic j j := by
    simp only [ppForm, map_sum, map_smul, realize_pair_single, standard, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
  rw [h, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, NormalCoordinates.basic_apply]
  apply Complex.ext <;> simp <;> ring

/-- For the standard metric on `ℂ²` one has `ΛL(1) = 2`. -/
theorem lower_wedge_one : lower (standard 2) (wedgeOp (standard 2) 1) = (2 : ℂ) • 1 := by
  rw [wedgeOp_apply, mul_one]
  exact_mod_cast lower_omega (standard_posDef 2)

theorem letter_type (s : Side) (u : H n) :
    ofType (match s with | .hol => 1 | .anti => 0) (match s with | .hol => 0 | .anti => 1)
      (ι ℂ (letter s u)) := by
  cases s
  · have h := pure_mem (1 : ℂ) (fun _ : Fin 1 ↦ u) (Fin.elim0 : Fin 0 → H n)
    simpa [ofType, word, ιMulti_apply] using h
  · have h := pure_mem (1 : ℂ) (Fin.elim0 : Fin 0 → H n) (fun _ : Fin 1 ↦ u)
    simpa [ofType, word, ιMulti_apply] using h

/-- In dimension `n` the commutator is multiplication by `n - 1` on one-forms. -/
theorem commutator_oneForm (ha : A.PosDef) (x : Letters n) :
    lower A (wedgeOp A (ι ℂ x)) - wedgeOp A (lower A (ι ℂ x)) = ((n : ℂ) - 1) • ι ℂ x := by
  have hx : x = letter .hol (splitHol n x) + letter .anti (splitAnti n x) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [letter, splitHol, splitAnti, append_addNat]
  have h₁ := commutator ha (letter_type .hol (splitHol n x))
  have h₂ := commutator ha (letter_type .anti (splitAnti n x))
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero] at h₁ h₂
  rw [hx, map_add, map_add, map_add, map_add, map_add, smul_add, ← h₁, ← h₂]
  abel

/-- The fundamental form has type `(1, 1)`. -/
theorem ppForm_type (A : Mat n) : ofType 1 1 (ppForm singleRow A) := by
  rw [ppForm]
  refine Finset.sum_induction _ _ (fun _ _ ↦ type_add) type_zero fun j _ ↦ ?_
  refine Finset.sum_induction _ _ (fun _ _ ↦ type_add) type_zero fun k _ ↦ type_smul _ ?_
  rw [singleRow_words, singleRow_words, pair_single]
  exact type_smul _ (FormComparison.ofType_mul (letter_type .hol _) (letter_type .anti _))

/-- The product with the fundamental form, on alternating forms. -/
theorem realize_wedgeOp {k : ℕ} {w : Alg n} (hw : w ∈ ⋀[ℂ]^k (Letters n)) :
    realize (2 + k) (wedgeOp A w) =
      FormComparison.complexWedge (realize 2 (ppForm singleRow A)) (realize k w) := by
  rw [wedgeOp_apply]
  exact FormComparison.realize_mul (FormComparison.mem_exteriorPower_of_type (ppForm_type A)) hw

/-- **The Lefschetz commutator on alternating forms.** For a complex-valued alternating form `g` of
type `(p, q)`, the form of `(ΛL - LΛ) g` is `(n - p - q) g`. -/
theorem realize_commutator (ha : A.PosDef) {g : Alt n (p + q)}
    (hg : g.IsOfType (FormComparison.mulI n) p q) :
    realize (p + q) (lower A (wedgeOp A (encode g)) - wedgeOp A (lower A (encode g))) =
      ((n : ℂ) - p - q) • g := by
  rw [commutator ha (FormComparison.ofType_encode hg), map_smul, realize_encode]

/-- For the standard metric on `ℂ²` one has `(ΛL - LΛ) α = α` for every one-form `α`. -/
theorem realize_commutator_standard (α : Alt 2 1) :
    realize 1 (lower (standard 2) (wedgeOp (standard 2) (encode α)) -
      wedgeOp (standard 2) (lower (standard 2) (encode α))) = α := by
  obtain ⟨x, hx⟩ : ∃ x : Letters 2, ι ℂ x = encode α := by
    simpa [exteriorPower] using FormComparison.encode_mem α
  rw [← hx, commutator_oneForm (standard_posDef 2), hx, map_smul, realize_encode]
  norm_num

end ComplexGeometry.Lefschetz
