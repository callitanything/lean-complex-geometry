module

public import ANNS.ChapterIII.RealAlternatingExpansion
public import ANNS.ChapterIII.BladeBidegree
public import ANNS.ChapterIII.FrameNaturality
public import ANNS.ChapterIII.StarBidegree
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Exterior words and complex alternating forms

Homogeneous elements of degree `d` of the exterior algebra on the letters `dzⱼ`, `dz̄ⱼ` are the same
as real alternating forms of degree `d` on `ℂⁿ` with complex values.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ExteriorAlgebra ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame

variable {n d p q : ℕ}

theorem evalOne_letters (i j : Fin (n * 2)) :
    evalOne (paired n j) (letters n i) = if i = j then 1 else 0 := by
  rw [eval_coord, ← pairedBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs <;> simp_all

theorem linearIndependent_letters : LinearIndependent ℂ (letters n) := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  have h' := congrArg (evalOne (paired n j)) h
  simpa [map_sum, evalOne_letters] using h'

/-- The real and imaginary coordinate covectors are a complex basis of the letters. -/
def lettersBasis (n : ℕ) : Module.Basis (Fin (n * 2)) ℂ (Letters n) :=
  Module.Basis.mk linearIndependent_letters
    (linearIndependent_letters.span_eq_top_of_card_eq_finrank' (by simp [mul_two])).ge

theorem coe_lettersBasis : ⇑(lettersBasis n) = letters n := Module.Basis.coe_mk _ _

/-- The basis of words in the real and imaginary covectors. -/
theorem coe_exteriorPower_lettersBasis (s : RealIndex n d) :
    (((lettersBasis n).exteriorPower d s : ⋀[ℂ]^d (Letters n)) : Alg n) = realWord s := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, realWord, coe_lettersBasis]
  rfl

/-- An element of degree `d` is recovered from the values of its form on coordinate vectors. -/
theorem encode_realize {w : Alg n} (hw : w ∈ ⋀[ℂ]^d (Letters n)) : encode (realize d w) = w := by
  let b := (lettersBasis n).exteriorPower d
  have hs : w = ∑ s, b.repr ⟨w, hw⟩ s • realWord s := by
    have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun s _ ↦
      congrArg (_ • ·) (coe_exteriorPower_lettersBasis s))
  have hc (t : RealIndex n d) : atBasis (realize d w) t = b.repr ⟨w, hw⟩ t := by
    have hv (s : RealIndex n d) : evaluate (paired n ∘ subtuple t) (realWord s) =
        if s = t then 1 else 0 := by
      have hb : exteriorPower.ιMulti ℝ d (paired n ∘ subtuple t) =
          (pairedBasis n).exteriorPower d t := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        rfl
      rw [word_coord, hb, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp_all
    rw [atBasis, realize_apply]
    conv_lhs => rw [hs]
    simp [map_sum, hv]
  rw [encode]
  conv_rhs => rw [hs]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (· • _) (hc s)

theorem mem_exteriorPower_of_type {w : Alg n} (hw : ofType p q w) :
    w ∈ ⋀[ℂ]^(p + q) (Letters n) := by
  refine type_induction (fun t ↦ t ∈ ⋀[ℂ]^(p + q) (Letters n)) (fun J K ↦ ?_)
    (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _) (fun a _ ↦ Submodule.smul_mem _ a) hw
  rw [← cardinal J K]
  change (Pi.basisFun ℂ (Fin (n + n))).ExteriorAlgebra (code J K) ∈ _
  rw [ExteriorAlgebra.basis_apply]
  exact ιMulti_range ℂ _ ⟨_, rfl⟩

/-- An element of type `(p, q)` is determined by its alternating form. -/
theorem realize_injective_of_type {w w' : Alg n} (hw : ofType p q w) (hw' : ofType p q w')
    (h : realize (p + q) w = realize (p + q) w') : w = w' := by
  rw [← encode_realize (mem_exteriorPower_of_type hw), h,
    encode_realize (mem_exteriorPower_of_type hw')]

/-- Multiplication by `i` as a real linear map. -/
def mulI (n : ℕ) : H n →L[ℝ] H n := (Complex.I • ContinuousLinearMap.id ℂ (H n)).restrictScalars ℝ

/-- A word in letters on which `i` acts by scalars is an eigenvector of the derivation of `i`. -/
theorem alternatingDerivation_word (u : Fin d → Letters n) (ε : Fin d → ℂ)
    (h : ∀ i v, evalOne (Complex.I • v) (u i) = ε i * evalOne v (u i)) :
    (mulI n).alternatingDerivation (realize d (ιMulti ℂ d u)) =
      (∑ i, ε i) • realize d (ιMulti ℂ d u) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  let A : Matrix (Fin d) (Fin d) ℂ := .of fun i j ↦ evalOne (v j) (u i)
  have hA (w : Fin d → H n) : realize d (ιMulti ℂ d u) w =
      (Matrix.of fun i j ↦ evalOne (w j) (u i)).det := by
    rw [realize_apply, evaluate_det, ← Matrix.det_transpose]
    rfl
  rw [ContinuousLinearMap.alternatingDerivation_apply, smul_apply, hA]
  have hu (j : Fin d) : realize d (ιMulti ℂ d u) (Function.update v j (mulI n (v j))) =
      (A.updateCol j fun i ↦ (Matrix.diagonal ε * A) i j).det := by
    rw [hA]
    congr 1
    ext i k
    rw [Matrix.of_apply, Matrix.updateCol_apply, Matrix.diagonal_mul]
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, ite_eq_left rfl]
      exact h i _
    · rw [Function.update_of_ne hk, ite_eq_right hk]
      rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hu j, Matrix.sum_det_updateCol_eq_trace_adjugate_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul,
    smul_eq_mul, mul_comm]

theorem evalOne_I_hol (u v : H n) :
    evalOne (Complex.I • v) (letter .hol u) = Complex.I * evalOne v (letter .hol u) := by
  rw [hol, hol, dotProduct_smul, smul_eq_mul]

theorem evalOne_I_anti (u v : H n) :
    evalOne (Complex.I • v) (letter .anti u) = -Complex.I * evalOne v (letter .anti u) := by
  have h : (starRingEnd (H n)) (Complex.I • v) = -Complex.I • (starRingEnd (H n)) v := by
    funext i
    simp
  rw [anti, anti, h, dotProduct_smul, smul_eq_mul]

/-- The derivation of `i` on the form of a basis element. -/
theorem alternatingDerivation_blade (J : Positivity.Index p n) (K : Positivity.Index q n) :
    (mulI n).alternatingDerivation (realize (p + q) (blade (code J K))) =
      (((p : ℂ) - q) * Complex.I) • realize (p + q) (blade (code J K)) := by
  rw [blade, ← monomial_basis, monomial, word, word, ιMulti_mul_ιMulti]
  refine (alternatingDerivation_word _
    (Fin.append (fun _ : Fin p ↦ Complex.I) fun _ : Fin q ↦ -Complex.I) fun i v ↦ ?_).trans ?_
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simp only [Fin.append_left, Function.comp_apply]
      exact evalOne_I_hol _ v
    · simp only [Fin.append_right, Function.comp_apply]
      exact evalOne_I_anti _ v
  · congr 1
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The form of an element of type `(p, q)` has type `(p, q)`. -/
theorem isOfType_realize {w : Alg n} (hw : ofType p q w) :
    (realize (p + q) w).IsOfType (mulI n) p q :=
  ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, type_induction
    (fun t ↦ (mulI n).alternatingDerivation (realize (p + q) t) =
      (((p : ℂ) - q) * Complex.I) • realize (p + q) t) alternatingDerivation_blade
      (by rw [map_zero, map_zero]; exact ContinuousAlternatingMap.ext fun _ ↦ (mul_zero _).symm)
      (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, smul_add])
        (fun a x hx ↦ by rw [map_smul, map_smul, hx, smul_comm]) hw⟩

theorem encode_mem (g : Alt n d) : encode g ∈ ⋀[ℂ]^d (Letters n) :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ιMulti_range ℂ _ ⟨_, rfl⟩)

theorem exists_type_blade (s : Set.powersetCard (Fin (n + n)) d) : ∃ a b : ℕ, a + b = d ∧
    ofType a b (blade s.val) ∧ (mulI n).alternatingDerivation (realize d (blade s.val)) =
      (((a : ℂ) - b) * Complex.I) • realize d (blade s.val) := by
  obtain ⟨a, b, J, K, h⟩ := exterior_decode s.val
  have hd : a + b = d := by
    rw [← cardinal J K, h]
    exact s.property
  subst hd
  exact ⟨a, b, rfl, h ▸ degree_blade J K, h ▸ alternatingDerivation_blade J K⟩

/-- A homogeneous element is a combination of the basis elements of its degree. -/
theorem exists_sum_blade {w : Alg n} (hw : w ∈ ⋀[ℂ]^d (Letters n)) :
    ∃ c : Set.powersetCard (Fin (n + n)) d → ℂ, w = ∑ s, c s • blade s.val := by
  let b := (Pi.basisFun ℂ (Fin (n + n))).exteriorPower d
  refine ⟨fun s ↦ b.repr ⟨w, hw⟩ s, ?_⟩
  have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
  rw [Submodule.coe_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun s _ ↦ congrArg (_ • ·) ?_)
  rw [exteriorPower.basis_apply]
  exact (basis_apply_powersetCard _ s).symm

/-- A form of type `(p, q)` comes from an element of type `(p, q)`. -/
theorem ofType_encode {g : Alt n (p + q)} (hg : g.IsOfType (mulI n) p q) :
    ofType p q (encode g) := by
  obtain ⟨c, hc⟩ := exists_sum_blade (encode_mem g)
  choose a b hab ht hd using exists_type_blade (n := n) (d := p + q)
  let l (s : Set.powersetCard (Fin (n + n)) (p + q)) : ℂ :=
    ((a s : ℂ) - b s) * Complex.I - ((p : ℂ) - q) * Complex.I
  let z : Alg n := ∑ s, (c s * l s) • blade s.val
  have hgc : g = ∑ s, c s • realize (p + q) (blade s.val) := by
    conv_lhs => rw [← realize_encode g, hc]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _
  have hz : realize (p + q) z = 0 := by
    have h := (ContinuousAlternatingMap.isOfType_iff.mp hg).2
    rw [hgc, map_sum, Finset.smul_sum] at h
    rw [map_sum, ← sub_eq_zero.mpr h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, hd s, smul_smul, smul_smul]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    let r : ℂ := realize (p + q) (blade s.val) v
    change (c s * (((a s : ℂ) - b s) * Complex.I - ((p : ℂ) - q) * Complex.I)) * r =
      c s * (((a s : ℂ) - b s) * Complex.I) * r - ((p : ℂ) - q) * Complex.I * c s * r
    ring
  have hz' : z ∈ ⋀[ℂ]^(p + q) (Letters n) := Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (by
      rw [blade, exteriorBasis, basis_apply_powersetCard]
      exact ιMulti_range ℂ _ ⟨_, rfl⟩)
  have h0 : z = 0 := by
    rw [← encode_realize hz', hz]
    simp [encode, atBasis]
  have hli := (exteriorBasis n).linearIndependent.comp
    (Subtype.val : Set.powersetCard (Fin (n + n)) (p + q) → _) Subtype.val_injective
  have hcz := Fintype.linearIndependent_iff.mp hli _ h0
  rw [hc]
  refine Finset.sum_induction _ (ofType p q) (fun _ _ ↦ type_add) type_zero fun s _ ↦ ?_
  rcases mul_eq_zero.mp (hcz s) with h | h
  · rw [h, zero_smul]
    exact type_zero
  · have h₁ : ((a s : ℂ) - b s) = (p : ℂ) - q :=
      mul_right_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp h)
    have h₂ : (a s : ℤ) - b s = p - q := by exact_mod_cast h₁
    have h₃ := hab s
    have h₄ : a s = p ∧ b s = q := by omega
    have h₅ := ht s
    rw [h₄.1, h₄.2] at h₅
    exact type_smul _ h₅

end ComplexGeometry.FormComparison
