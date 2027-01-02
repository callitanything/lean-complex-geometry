module

import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator
public import ANNS.ChapterIII.FrameGram
import ComplexGeometry.Manifold.Hermitian.TwoForm
public import ANNS.ChapterIII.MetricStar

/-!
# The inner product of forms in an orthonormal frame

For a real orthonormal frame of a Hermitian metric, the inner product that the metric induces on
complex-valued forms of degree `k` is the sum, over the increasing `k`-tuples of the frame, of the
products of the values. No factorial occurs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.Lefschetz
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexTangent ExteriorAlgebra
open ANNS.ChapterIII.Bidegree.Frame ANNS.ChapterIII.Positivity
open scoped ComplexOrder Matrix ComplexConjugate

variable {n k N : ℕ} {A : Mat n}

/-- The Cauchy–Binet formula for the Gram matrix of two families. -/
theorem sum_minors (X Y : Matrix (Fin k) (Fin N) ℂ) :
    ∑ J : Index k N, (X.submatrix id J).det * conj (Y.submatrix id J).det = (X * Yᴴ).det := by
  rw [cauchy_binet]
  refine Finset.sum_congr rfl fun J _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [← Matrix.det_transpose, ← Matrix.det_transpose (X * _), Matrix.transpose_mul,
      Matrix.transpose_transpose, selector_mul]
    rfl
  · rw [selector_mul]
    exact (Matrix.det_conjTranspose (Y.submatrix id J)).symm

/-- The coordinates of a word are its minors. -/
theorem word_expansion (x : Fin k → Letters n) : ιMulti ℂ k x =
    ∑ J : Index k (n + n), (Matrix.of fun i j ↦ x i (J j)).det •
      blade (Set.powersetCard.ofFinEmbEquiv J).val := by
  let b := (Pi.basisFun ℂ (Fin (n + n))).exteriorPower k
  have h := congrArg Subtype.val (b.sum_repr (exteriorPower.ιMulti ℂ k x))
  rw [Submodule.coe_sum, ← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv] at h
  refine h.symm.trans (Finset.sum_congr rfl fun J _ ↦ ?_)
  rw [Submodule.coe_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Module.Basis.coord_apply, Pi.basisFun_repr]
  · rw [exteriorPower.basis_apply]
    exact (basis_apply_powersetCard _ _).symm

/-- The inner product of two words is the Gram determinant. -/
theorem gram_word (x y : Fin k → Letters n) : gram (ιMulti ℂ k x) (ιMulti ℂ k y) =
    (Matrix.of fun i j ↦ gram (ι ℂ (x i)) (ι ℂ (y j))).det := by
  have h : (Matrix.of fun i j ↦ gram (ι ℂ (x i)) (ι ℂ (y j))) =
      (Matrix.of x : Matrix (Fin k) (Fin (n + n)) ℂ) * (Matrix.of y)ᴴ := by
    ext i j
    rw [Matrix.of_apply, gram_ι, Matrix.mul_apply]
    rfl
  let G (w : Alg n) : Alg n →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ gram v w
      map_add' := fun u v ↦ gram_add u v w
      map_smul' := fun c v ↦ gram_smul c v w }
  have hs {J K : Index k (n + n)} : (Set.powersetCard.ofFinEmbEquiv J).val =
      (Set.powersetCard.ofFinEmbEquiv K).val ↔ J = K :=
    Subtype.val_injective.eq_iff.trans (Set.powersetCard.ofFinEmbEquiv.injective.eq_iff)
  have hc (y : Fin k → Letters n) (J : Index k (n + n)) :
      gram (ιMulti ℂ k y) (blade (Set.powersetCard.ofFinEmbEquiv J).val) =
        (Matrix.of fun i j ↦ y i (J j)).det := by
    change G _ _ = _
    rw [word_expansion y, map_sum]
    simp only [map_smul]
    change ∑ K : Index k (n + n), (Matrix.of fun i j ↦ y i (K j)).det •
      FiberHodge.gram (blade (Set.powersetCard.ofFinEmbEquiv K).val)
        (blade (Set.powersetCard.ofFinEmbEquiv J).val) = _
    refine (Finset.sum_eq_single J (fun K _ hK ↦ ?_) (by simp)).trans ?_
    · rw [gram_basis, ite_eq_right (mt hs.mp hK), smul_zero]
    · rw [gram_basis, ite_eq_left rfl, smul_eq_mul, mul_one]
  rw [h, ← sum_minors]
  change G _ _ = _
  rw [word_expansion x, map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_smul]
  change (Matrix.of fun i j ↦ x i (J j)).det • FiberHodge.gram
    (blade (Set.powersetCard.ofFinEmbEquiv J).val) (ιMulti ℂ k y) = _
  rw [gram_symm, hc]
  rfl

theorem metricGram_word (ha : A.PosDef) (x y : Fin k → Letters n) :
    metricGram A (ιMulti ℂ k x) (ιMulti ℂ k y) =
      (Matrix.of fun i j ↦ metricGram A (ι ℂ (x i)) (ι ℂ (y j))).det := by
  obtain ⟨B, -, e⟩ := formula_97 ha
  simp only [normal_gram e]
  have hb (x : Fin k → Letters n) : back B (ιMulti ℂ k x) = ιMulti ℂ k (cotangent B ∘ x) :=
    ExteriorAlgebra.map_apply_ιMulti _ _
  have h₁ (x : Letters n) : back B (ι ℂ x) = ι ℂ (cotangent B x) :=
    ExteriorAlgebra.map_apply_ι _ _
  simp only [hb, gram_word, h₁, Function.comp_apply]

/-- **The inner product of forms in an orthonormal frame.** If the inner product of covectors is the
sum over the values on the vectors `b`, then the inner product of forms of degree `k` is the sum
over the values on the increasing `k`-tuples of `b`. -/
theorem metricGram_eq_sum (ha : A.PosDef) (b : Fin N → H n)
    (hb : ∀ x y : Letters n, metricGram A (ι ℂ x) (ι ℂ y) =
      ∑ m, evalOne (b m) x * conj (evalOne (b m) y))
    {v w : Alg n} (hv : v ∈ ⋀[ℂ]^k (Letters n)) (hw : w ∈ ⋀[ℂ]^k (Letters n)) :
    metricGram A v w = ∑ J : Index k N, realize k v (b ∘ J) * conj (realize k w (b ∘ J)) := by
  have hword (x y : Fin k → Letters n) : metricGram A (ιMulti ℂ k x) (ιMulti ℂ k y) =
      ∑ J : Index k N, realize k (ιMulti ℂ k x) (b ∘ J) *
        conj (realize k (ιMulti ℂ k y) (b ∘ J)) := by
    let X (x : Fin k → Letters n) : Matrix (Fin k) (Fin N) ℂ := .of fun i m ↦ evalOne (b m) (x i)
    have hr (x : Fin k → Letters n) (J : Index k N) :
        realize k (ιMulti ℂ k x) (b ∘ J) = ((X x).submatrix id J).det := by
      rw [realize_apply, evaluate_det, ← Matrix.det_transpose]
      rfl
    simp only [hr, sum_minors, metricGram_word ha, hb]
    rfl
  have hl (c : ℂ) (u v w : Alg n) :
      metricGram A (c • u + v) w = c * metricGram A u w + metricGram A v w := by
    simp only [metricGram, map_add, map_smul, gram_add, gram_smul]
  have hr (c : ℂ) (u v w : Alg n) :
      metricGram A w (c • u + v) = conj c * metricGram A w u + metricGram A w v := by
    simp only [metricGram, gram_add', gram_smul']
  rw [← ιMulti_span_fixedDegree] at hv hw
  have h₀ (w : Alg n) : metricGram A 0 w = 0 := by simp [metricGram]
  have h₀' (w : Alg n) : metricGram A w 0 = 0 := by simp [metricGram]
  have hra (u v : Alg n) (t : Fin k → H n) :
      realize k (u + v) t = realize k u t + realize k v t := by rw [map_add]; rfl
  have hrs (c : ℂ) (u : Alg n) (t : Fin k → H n) :
      realize k (c • u) t = c * realize k u t := by rw [map_smul]; rfl
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, rfl⟩
      exact hword x y
    · simp [h₀']
    · intro u v _ _ hu hv
      have h := hr 1 u v (ιMulti ℂ k x)
      rw [one_smul, map_one, one_mul] at h
      rw [h, hu, hv, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ ↦ by rw [hra, map_add, mul_add]
    · intro c u _ hu
      have h := hr c u 0 (ιMulti ℂ k x)
      rw [add_zero, h₀', add_zero] at h
      rw [h, hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by rw [hrs, map_mul]; ring
  · simp [h₀]
  · intro u v _ _ hu hv
    have h := hl 1 u v w
    rw [one_smul, one_mul] at h
    rw [h, hu, hv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [hra, add_mul]
  · intro c u _ hu
    have h := hl c u 0 w
    rw [add_zero, h₀, add_zero] at h
    rw [h, hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [hrs]; ring

/-- The real inner product of the Hermitian matrix `A`, as a complex number, for which
`i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ` is `g(i·, ·)`. -/
def realInner (A : Mat n) (v w : H n) : ℂ :=
  realize 2 (ppForm singleRow A) ![v, Complex.I • w]

/-- For a Hermitian matrix this is the real inner product of the vendored theory. -/
theorem realInner_eq (ha : A.IsHermitian) (v w : H n) :
    realInner A v w = (OneOne.g A v w : ℂ) := by
  rw [realInner, realize_pp, realize11_apply, g_J ha, J_realIn]
  rfl

theorem realInner_one (v w : H n) :
    realInner (1 : Mat n) v w = ∑ j, (v j * conj (w j) + w j * conj (v j)) := by
  have h : realize 2 (ppForm singleRow (1 : Mat n)) =
      ∑ j, Complex.I • NormalCoordinates.basic j j := by
    simp only [ppForm, map_sum, realize_pair_single, Matrix.one_apply, ite_smul,
      zero_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [realInner, h, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, NormalCoordinates.basic_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_I]
  linear_combination (-(v j * conj (w j)) - w j * conj (v j)) * Complex.I_mul_I

theorem realInner_pull {B : Mat n} (e : pull A B = 1) (v w : H n) :
    realInner A (B *ᵥ v) (B *ᵥ w) = realInner 1 v w := by
  rw [realInner, realInner, ← e, ← back_oneOne]
  have h := realize_pull (Matrix.toLin' B).toContinuousLinearMap ![v, Complex.I • w]
    (ppForm singleRow A)
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) (h.trans ?_)
  · fin_cases i
    · rfl
    · exact (Matrix.mulVec_smul B Complex.I w).symm
  · simp

/-- A real basis that is orthonormal for `realInner A`, and for which the inner product of covectors
is the sum over the values on the basis. -/
theorem exists_frame (ha : A.PosDef) : ∃ b : Fin (n * 2) → H n,
    (∀ l m, realInner A (b l) (b m) = if l = m then 1 else 0) ∧
      ∀ x y : Letters n, metricGram A (ι ℂ x) (ι ℂ y) =
        ∑ m, evalOne (b m) x * conj (evalOne (b m) y) := by
  obtain ⟨B, -, e⟩ := formula_97 ha
  let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr : r * conj r = 1 / 2 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨fun m ↦ B *ᵥ (r • paired n m), fun l m ↦ ?_, fun x y ↦ ?_⟩
  · rw [realInner_pull e, realInner_one]
    have h (j : Fin n) : (r • paired n l) j * conj ((r • paired n m) j) +
        (r • paired n m) j * conj ((r • paired n l) j) =
          1 / 2 * (paired n l j * conj (paired n m j) + paired n m j * conj (paired n l j)) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      linear_combination (paired n l j * conj (paired n m j) +
        paired n m j * conj (paired n l j)) * hr
    simp only [h, ← Finset.mul_sum]
    obtain ⟨⟨a, s⟩, rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective m
    have hp₀ (a : Fin n) : paired n (finProdFinEquiv (a, 0)) = OneOne.e a := paired_left a
    have hp₁ (a : Fin n) : paired n (finProdFinEquiv (a, 1)) = Complex.I • OneOne.e a :=
      paired_right a
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    have hz (a : Fin n) (s : Fin 2) {j : Fin n} (hj : j ≠ a) :
        paired n (finProdFinEquiv (a, s)) j = 0 := by
      fin_cases s <;> simp [hp₀, hp₁, OneOne.e, hj]
    rcases eq_or_ne a c with rfl | hac
    · rw [Finset.sum_eq_single a (fun j _ hj ↦ by rw [hz a s hj, hz a t hj]; simp) (by simp)]
      fin_cases s <;> fin_cases t <;> simp [hp₀, hp₁, OneOne.e] <;> norm_num
    · rw [Finset.sum_eq_zero fun j _ ↦ ?_]
      · simp [hac]
      · rcases eq_or_ne j a with rfl | hj
        · rw [hz c t hac]; simp
        · rw [hz a s hj]; simp
  · have h₁ (x : Letters n) : back B (ι ℂ x) = ι ℂ (cotangent B x) :=
      ExteriorAlgebra.map_apply_ι _ _
    rw [normal_gram e, h₁, h₁, gram_ι]
    simp only [← evalOne_pull]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp₀ : paired n (finProdFinEquiv (i, 0)) = OneOne.e i := paired_left i
    have hp₁ : paired n (finProdFinEquiv (i, 1)) = Complex.I • OneOne.e i := paired_right i
    have h₀ (c : ℂ) (X : Letters n) : evalOne (c • OneOne.e i) X =
        X (Fin.castAdd n i) * c + X (Fin.natAdd n i) * conj c := by
      have hs : c • OneOne.e i = Pi.single i c := by
        funext j
        by_cases h : j = i <;> simp [OneOne.e, h]
      have hs' : conj (Pi.single i c : H n) = Pi.single i (conj c) := by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      change splitHol n X ⬝ᵥ _ + splitAnti n X ⬝ᵥ conj _ = _
      rw [hs, hs', dotProduct_single, dotProduct_single]
      rfl
    have hr' : conj r = r := Complex.conj_ofReal _
    have h₂ (X : Letters n) : evalOne (r • OneOne.e i) X =
        r * (X (Fin.castAdd n i) + X (Fin.natAdd n i)) := by
      rw [h₀, hr']
      ring
    have h₃ (X : Letters n) : evalOne (r • Complex.I • OneOne.e i) X =
        r * (Complex.I * (X (Fin.castAdd n i) - X (Fin.natAdd n i))) := by
      rw [smul_smul, h₀, map_mul, hr', Complex.conj_I]
      ring
    rw [Fin.sum_univ_two, hp₀, hp₁, h₂, h₂, h₃, h₃]
    simp only [map_mul, map_add, map_sub, Complex.conj_I]
    generalize cotangent B x (Fin.castAdd n i) = u
    generalize cotangent B x (Fin.natAdd n i) = v
    generalize cotangent B y (Fin.castAdd n i) = u'
    generalize cotangent B y (Fin.natAdd n i) = v'
    change u * conj u' + v * conj v' = _
    linear_combination (-(2 : ℂ) * (u * conj u' + v * conj v')) * hr +
      (r * conj r * (u - v) * (conj u' - conj v')) * Complex.I_mul_I

/-- The sum over an orthonormal frame does not depend on the frame. -/
theorem sum_frame_eq (b c : Fin (n * 2) → H n)
    (hb : ∀ l m, realInner A (b l) (b m) = if l = m then 1 else 0)
    (hc : ∀ l m, realInner A (c l) (c m) = if l = m then 1 else 0)
    (x y : Letters n) : ∑ m, evalOne (b m) x * conj (evalOne (b m) y) =
      ∑ m, evalOne (c m) x * conj (evalOne (c m) y) := by
  have hsum (v : H n) : v = ∑ j, (pairedBasis n).repr v j • paired n j :=
    ((pairedBasis n).sum_repr v).symm
  let R : H n →ₗ[ℝ] H n →ₗ[ℝ] ℂ := (twoFormBilin (realize 2 (ppForm singleRow A))).compl₂
    ((Complex.I • LinearMap.id : H n →ₗ[ℂ] H n).restrictScalars ℝ)
  let V (b : Fin (n * 2) → H n) : Matrix (Fin (n * 2)) (Fin (n * 2)) ℂ :=
    .of fun l j ↦ (((pairedBasis n).repr (b l) j : ℝ) : ℂ)
  let G : Matrix (Fin (n * 2)) (Fin (n * 2)) ℂ :=
    .of fun j k ↦ realInner A (paired n j) (paired n k)
  let φ (x : Letters n) : Fin (n * 2) → ℂ := fun j ↦ evalOne (paired n j) x
  have hV (b : Fin (n * 2) → H n)
      (hb : ∀ l m, realInner A (b l) (b m) = if l = m then 1 else 0) : (V b)ᵀ * V b = G⁻¹ := by
    have h : V b * G * (V b)ᵀ = 1 := by
      ext l m
      rw [Matrix.one_apply, ← hb l m, Matrix.mul_assoc, Matrix.mul_apply]
      have h₂ : realInner A (b l) (b m) = R (∑ j, (pairedBasis n).repr (b l) j • paired n j)
          (∑ k, (pairedBasis n).repr (b m) k • paired n k) := by
        rw [← hsum, ← hsum]
        rfl
      rw [h₂, LinearMap.map_sum₂]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul₂, map_sum, Matrix.mul_apply]
      refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [map_smul, Complex.real_smul, mul_comm]
      rfl
    have h₁ : (V b)ᵀ * (V b * G) = 1 := mul_eq_one_comm.mp h
    exact (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h₁)).symm
  have hs (b : Fin (n * 2) → H n) : ∑ m, evalOne (b m) x * conj (evalOne (b m) y) =
      φ x ⬝ᵥ (((V b)ᵀ * V b) *ᵥ (star (φ y))) := by
    have he (m) (x : Letters n) : evalOne (b m) x = (V b *ᵥ φ x) m := by
      have h : evalReal x (b m) = evalReal x (∑ j, (pairedBasis n).repr (b m) j • paired n j) :=
        congrArg _ (hsum (b m))
      refine h.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Complex.real_smul]
      rfl
    have hc (m) : conj ((V b *ᵥ φ y) m) = (V b *ᵥ star (φ y)) m := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) (Complex.conj_ofReal _) rfl
    simp only [he, hc]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rfl
  rw [hs, hs, hV b hb, hV c hc]

/-- **The inner product of forms in an orthonormal frame.** -/
theorem metricGram_eq_sum_frame (ha : A.PosDef) (b : Fin (n * 2) → H n)
    (hb : ∀ l m, realInner A (b l) (b m) = if l = m then 1 else 0)
    {v w : Alg n} (hv : v ∈ ⋀[ℂ]^k (Letters n)) (hw : w ∈ ⋀[ℂ]^k (Letters n)) :
    metricGram A v w =
      ∑ J : Index k (n * 2), realize k v (b ∘ J) * conj (realize k w (b ∘ J)) := by
  obtain ⟨c, hc, he⟩ := exists_frame ha
  exact metricGram_eq_sum ha b (fun x y ↦ (he x y).trans (sum_frame_eq c b hc hb x y)) hv hw

end ComplexGeometry.Lefschetz
