module

public import ANNS.ChapterIII.FrechetHodgeSplit
public import Mathlib.LinearAlgebra.Projection

/-!
# The even-to-odd operator of a smooth Hodge complex

The domain and codomain are products over all even and odd degrees. No
finite-dimensionality of these products is asserted. The component in degree
`2*i + 1` contains the differential from `2*i` and the adjoint from `2*i + 2`.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open ANNS.ChapterIII.FrechetHodge
open scoped InnerProductSpace

namespace ComplexGeometry.FrechetOperator

variable (C : ComplexData)

/-- The degree of even component `i` is `2 * i`. Recursion makes the step by two
hold by definitional equality. -/
@[expose] def evenDegree : ℕ → ℕ
  | 0 => 0
  | i + 1 => evenDegree i + 2

/-- The recursive index has the usual even value. -/
theorem evenDegree_eq (i : ℕ) : evenDegree i = 2 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [evenDegree, ih, Nat.mul_succ]

/-- The product of the spaces in even degrees of `C`, starting in degree zero. -/
abbrev EvenForms := ∀ i : ℕ, F C (evenDegree i)

/-- The product of the spaces in odd degrees of `C`, starting in degree one. -/
abbrev OddForms := ∀ i : ℕ, F C (evenDegree i + 1)

/-- At odd degree 2i+1, the differential of degree 2i and the adjoint
from degree 2i+2 both contribute. Degree zero has no preceding adjoint. -/
@[expose] def operator : EvenForms C →ₗ[ℂ] OddForms C where
  toFun u i := C.d (evenDegree i) (u i) + C.b (evenDegree i + 1) (u (i+1))
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' c u := by
    funext i
    simp [Pi.smul_apply, map_smul, smul_add]

/-- In the first component, degree zero has no preceding adjoint. -/
theorem operator_zero (u : EvenForms C) :
    operator C u 0 = C.d 0 (u 0) + C.b 1 (u 1) := rfl

/-- Two consecutive adjoints vanish, by adjointness and the square-zero differential. -/
theorem b_square (q : ℕ) (u : F C (q + 2)) : C.b q (C.b (q + 1) u) = 0 := by
  let v := C.b q (C.b (q + 1) u)
  apply (C.stage q).injective
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  change ⟪j C q (C.b q (C.b (q+1) u)), j C q v⟫_ℂ = 0
  have hv : C.d (q+1) (C.d q v) = 0 := by
    simpa using (ANNS.ChapterIII.DolbeaultQuotient.square C.d C.dSq q v)
  rw [adjoint', adjoint', hv, map_zero, inner_zero_right]

theorem component_zero (u : EvenForms C) (i : ℕ)
    (h : operator C u i = 0) :
    C.d (evenDegree i) (u i) = 0 ∧ C.b (evenDegree i+1) (u (i+1)) = 0 := by
  let a := C.d (evenDegree i) (u i)
  let b := C.b (evenDegree i+1) (u (i+1))
  have hab : a + b = 0 := h
  have ha : a ∈ Exact C (evenDegree i+1) := by
    change ∃ v, prev C (evenDegree i+1) v = a
    exact ⟨u i, rfl⟩
  have hb : b ∈ Coexact C (evenDegree i+1) := ⟨u (i+1), rfl⟩
  have ha' : a ∈ Coexact C (evenDegree i+1) := by
    have : a = -b := eq_neg_of_add_eq_zero_left hab
    rw [this]
    exact (Coexact C (evenDegree i+1)).neg_mem hb
  have hz : a = 0 := (Submodule.disjoint_def.mp (perp_disjoint C (evenDegree i+1)
    (exact_coexact C (evenDegree i+1)))) a ha ha'
  have hz' : b = 0 := by simpa [hz] using hab
  exact ⟨hz, hz'⟩

/-- Families whose even components are harmonic. -/
@[expose] def evenHarmonic : Submodule ℂ (EvenForms C) :=
  Submodule.pi Set.univ (fun i ↦ Harmonic C (evenDegree i))

theorem mem_kernel_iff (u : EvenForms C) :
    u ∈ (operator C).ker ↔ u ∈ evenHarmonic C := by
  constructor
  · intro hu
    have h0 : operator C u = 0 := LinearMap.mem_ker.mp hu
    simp only [evenHarmonic, Submodule.mem_pi, Set.mem_univ, true_implies]
    intro i
    apply (is_harmonic C (evenDegree i) (u i)).mpr
    constructor
    · exact (component_zero C u i (congrFun h0 i)).1
    · cases i with
      | zero => simp [evenDegree, down]
      | succ i =>
        have hb := (component_zero C u i (congrFun h0 i)).2
        simpa [evenDegree, down] using hb
  · intro hu
    simp only [evenHarmonic, Submodule.mem_pi, Set.mem_univ, true_implies] at hu
    apply LinearMap.mem_ker.mpr
    funext i
    have hd := ((is_harmonic C (evenDegree i) (u i)).mp (hu i)).1
    have hb := ((is_harmonic C (evenDegree (i+1)) (u (i+1))).mp (hu (i+1))).2
    change C.d (evenDegree i) (u i) + C.b (evenDegree i + 1) (u (i+1)) = 0
    rw [hd, zero_add]
    simpa [evenDegree, down] using hb

/-- A differential has a coexact primitive after Hodge decomposition. -/
theorem differential_coexact (q : ℕ) (h : Regular C) (hf : FiniteCohomology C)
    (u : F C q) : ∃ w : F C (q+1), C.d q (C.b q w) = C.d q u := by
  obtain ⟨v,a,w,hu⟩ := decomposition C q h hf u
  refine ⟨w, ?_⟩
  rw [hu, map_add, map_add, ((is_harmonic C q v).mp v.property).1,
    d_prev, zero_add, zero_add]

/-- An adjoint has an exact primitive after Hodge decomposition. -/
theorem adjoint_exact (q : ℕ) (h : Regular C) (hf : FiniteCohomology C)
    (u : F C (q+1)) : ∃ a : F C q, C.b q (C.d q a) = C.b q u := by
  obtain ⟨v,a,w,hu⟩ := decomposition C (q+1) h hf u
  have hv : C.b q v = 0 := ((is_harmonic C (q+1) v).mp v.property).2
  refine ⟨a, ?_⟩
  rw [hu, map_add, map_add, hv, b_square, zero_add, add_zero]
  rfl

/-- Families whose odd components are exact plus coexact. -/
@[expose] def oddRest : Submodule ℂ (OddForms C) :=
  Submodule.pi Set.univ (fun i ↦ Exact C (evenDegree i + 1) ⊔ Coexact C (evenDegree i + 1))

/-- The odd components in the image are sums of exact and coexact terms. This inclusion
holds for any smooth Hodge complex. -/
theorem range_le_rest : (operator C).range ≤ oddRest C := by
  rintro y ⟨u,rfl⟩
  simp only [oddRest, Submodule.mem_pi, Set.mem_univ, true_implies]
  intro i
  apply Submodule.mem_sup.mpr
  exact ⟨_, ⟨u i, rfl⟩, _, ⟨u (i+1), rfl⟩, rfl⟩

private theorem rest_le_range (h : Regular C) (hf : FiniteCohomology C) :
    oddRest C ≤ (operator C).range := by
  intro y hy
  simp only [oddRest, Submodule.mem_pi, Set.mem_univ, true_implies] at hy
  have hy' (i : ℕ) : ∃ a : F C (evenDegree i), ∃ w : F C (evenDegree i + 2),
      y i = C.d (evenDegree i) a + C.b (evenDegree i + 1) w := by
    obtain ⟨x,hx,z,hz,he⟩ := Submodule.mem_sup.mp (hy i)
    obtain ⟨a,ha⟩ := hx
    obtain ⟨w,hw⟩ := hz
    exact ⟨a,w,he.symm.trans (congrArg₂ (· + ·) ha.symm hw.symm)⟩
  choose a w hy' using hy'
  have hs (i : ℕ) := differential_coexact C (evenDegree i) h hf (a i)
  have ht (i : ℕ) := adjoint_exact C (evenDegree i + 1) h hf (w i)
  choose s hs using hs
  choose t ht using ht
  let u : EvenForms C := fun
    | 0 => C.b 0 (s 0)
    | i+1 => C.b (evenDegree i + 2) (s (i+1)) + C.d (evenDegree i + 1) (t i)
  refine ⟨u, ?_⟩
  funext i
  change C.d (evenDegree i) (u i) + C.b (evenDegree i + 1) (u (i+1)) = y i
  rw [hy' i, ← hs i, ← ht i]
  have hd : C.d (evenDegree i) (u i) = C.d (evenDegree i) (C.b (evenDegree i) (s i)) := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [u, map_add]
      change C.d (evenDegree i + 2) (C.b (evenDegree i + 2) (s (i+1))) +
        C.d (evenDegree i + 2) (C.d (evenDegree i + 1) (t i)) =
          C.d (evenDegree i + 2) (C.b (evenDegree i + 2) (s (i+1)))
      have hz : C.d (evenDegree i + 2) (C.d (evenDegree i + 1) (t i)) = 0 := by
        simpa using (ANNS.ChapterIII.DolbeaultQuotient.square C.d C.dSq (evenDegree i + 1) (t i))
      rw [hz, add_zero]
  have hb : C.b (evenDegree i + 1) (u (i+1)) =
      C.b (evenDegree i + 1) (C.d (evenDegree i + 1) (t i)) := by
    simp only [u, map_add]
    rw [b_square]
    simp
  rw [hd,hb]

/-- For a regular complex with finite cohomology the image consists exactly of the
families of exact plus coexact odd components. -/
theorem range_eq_rest (h : Regular C) (hf : FiniteCohomology C) :
    (operator C).range = oddRest C :=
  le_antisymm (range_le_rest C) (rest_le_range C h hf)

/-- Families whose odd components are harmonic. -/
@[expose] def oddHarmonic : Submodule ℂ (OddForms C) :=
  Submodule.pi Set.univ (fun i ↦ Harmonic C (evenDegree i + 1))

theorem rest_harmonic_isCompl (h : Regular C) (hf : FiniteCohomology C) :
    IsCompl (oddRest C) (oddHarmonic C) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    simp only [oddRest, Submodule.mem_pi, Set.mem_univ, true_implies] at hx
    simp only [oddHarmonic, Submodule.mem_pi, Set.mem_univ, true_implies] at hy
    funext i
    exact (Submodule.disjoint_def.mp (direct_sum C (evenDegree i + 1) h hf).1.disjoint.symm)
      (x i) (hx i) (hy i)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx (i : ℕ) : ∃ a ∈ (Exact C (evenDegree i+1) ⊔ Coexact C (evenDegree i+1)),
        ∃ b ∈ Harmonic C (evenDegree i+1), x i = a + b := by
      have hi := (direct_sum C (evenDegree i+1) h hf).1.symm
      have hk : x i ∈ (Exact C (evenDegree i+1) ⊔ Coexact C (evenDegree i+1)) ⊔
          Harmonic C (evenDegree i+1) := by rw [hi.sup_eq_top]; trivial
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hk
      exact ⟨a,ha,b,hb,he.symm⟩
    choose a ha b hb he using hx
    apply Submodule.mem_sup.mpr
    refine ⟨a, ?_, b, ?_, ?_⟩
    · simpa [oddRest] using ha
    · simpa [oddHarmonic] using hb
    · funext i
      exact (he i).symm

@[expose] def kernelHarmonic : (operator C).ker ≃ₗ[ℂ] evenHarmonic C :=
  LinearEquiv.ofEq _ _ (Submodule.ext (mem_kernel_iff C))

@[expose] def cokernelHarmonic (h : Regular C) (hf : FiniteCohomology C) :
    (OddForms C ⧸ (operator C).range) ≃ₗ[ℂ] oddHarmonic C := by
  rw [range_eq_rest C h hf]
  exact (oddRest C).quotientEquivOfIsCompl (oddHarmonic C) (rest_harmonic_isCompl C h hf)

end ComplexGeometry.FrechetOperator
