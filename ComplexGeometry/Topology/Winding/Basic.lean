module

public import ANNS.ChapterI.LineExponential
public import ComplexGeometry.Topology.Homology.Singular.SingularTriangle
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Integer increments of normalized logarithms on singular edges

The pointwise reference logarithm need not be continuous. The increment of
its sheet number along an edge uses a continuous logarithm on that edge.
The three increments around a triangle in the punctured plane sum to zero.
-/

@[expose] public noncomputable section

open ANNS.LineClass Convexity unitInterval CategoryTheory
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

/-- Pointwise normalized logarithm relative to the principal branch. -/
def reference (z : ℂ) : ℂ := Complex.log z / period

theorem exp_reference {z : ℂ} (hz : z ≠ 0) : (Exp (reference z)).val = z := by
  change Complex.exp (Complex.log z / period * period) = z
  rw [div_mul_cancel₀ _ period_ne, Complex.exp_log hz]

/-- Index of the sheet containing a chosen lift of `z`. -/
def sheet (z l : ℂ) : ℤ :=
  if h : ∃ n : ℤ, l - reference z = n then h.choose else 0

theorem cast_sheet {z l : ℂ} (hl : (Exp l).val = z) :
    (sheet z l : ℂ) = l - reference z := by
  have hz : z ≠ 0 := by rw [← hl]; exact (Exp l).ne_zero
  have he : Exp (l - reference z) = 1 := by
    rw [exp_sub, div_eq_one]
    apply Units.ext
    exact hl.trans (exp_reference hz).symm
  have hex := (exp_one_iff _).mp he
  unfold sheet
  rw [dite_eq_left hex]
  exact hex.choose_spec.symm

/-- Signed increment. Outside the domain of path lifting the extension is zero. -/
def turn (f : I → ℂ) : ℤ :=
  if h : ∃ L : I → ℂ, Continuous L ∧ ∀ t, (Exp (L t)).val = f t then
    sheet (f 1) (h.choose 1) - sheet (f 0) (h.choose 0)
  else 0

theorem turn_eq {f L : I → ℂ} (hc : Continuous L) (he : ∀ t, (Exp (L t)).val = f t) :
    turn f = sheet (f 1) (L 1) - sheet (f 0) (L 0) := by
  have hex : ∃ V : I → ℂ, Continuous V ∧ ∀ t, (Exp (V t)).val = f t := ⟨L, hc, he⟩
  unfold turn
  rw [dite_eq_left hex]
  let V := hex.choose
  have hV := hex.choose_spec
  have hconst : V 1 - L 1 = V 0 - L 0 := by
    apply integral_constant (hV.1.sub hc)
    intro t
    change Exp (V t - L t) = 1
    rw [exp_sub, div_eq_one]
    apply Units.ext
    exact (hV.2 t).trans (he t).symm
  apply (Int.cast_injective : Function.Injective (fun m : ℤ ↦ (m : ℂ)))
  simp only [Int.cast_sub, cast_sheet (hV.2 1), cast_sheet (hV.2 0),
    cast_sheet (he 1), cast_sheet (he 0)]
  linear_combination hconst

theorem cast_turn {f L : I → ℂ} (hc : Continuous L) (he : ∀ t, (Exp (L t)).val = f t) :
    (turn f : ℂ) = L 1 - L 0 - reference (f 1) + reference (f 0) := by
  rw [turn_eq hc he]
  rw [Int.cast_sub, cast_sheet (he 1), cast_sheet (he 0)]
  ring

theorem turn_eq_zero_of_eq_zero {f : I → ℂ} {t : I} (ht : f t = 0) :
    turn f = 0 := by
  unfold turn
  apply dite_eq_right
  rintro ⟨L, _, he⟩
  have h := he t
  rw [ht] at h
  exact (Exp (L t)).ne_zero h

private theorem triangle_contractible : ContractibleSpace Triangle := by
  apply (contractible_iff_id_nullhomotopic Triangle).mpr
  refine ⟨StdSimplex.single 0, ⟨?_⟩⟩
  let F : I × Triangle → Triangle := fun v ↦
    convexCombPair (R := ℝ) (unitInterval.symm v.1 : ℝ) (v.1 : ℝ)
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) v.2 (StdSimplex.single 0)
  have hcont : Continuous F := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, F, StdSimplex.weights_convexCombPair, add_apply,
      smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
    have hx : Continuous (fun v : I × Triangle ↦ v.2.weights i) :=
      (StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd
    have ht : Continuous (fun v : I × Triangle ↦ (v.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  refine ⟨⟨F, hcont⟩, ?_, ?_⟩
  · intro x
    simp [F]
  · intro x
    simp [F]

theorem turn_triangle (s : C(Triangle, ℂ)) (hs : ∀ x, s x ≠ 0) :
    turn (face 0 s) - turn (face 1 s) + turn (face 2 s) = 0 := by
  let : ContractibleSpace Triangle := triangle_contractible
  let g : Triangle → ℂˣ := fun x ↦ Units.mk0 (s x) (hs x)
  have hg : Continuous g := by
    apply Units.continuous_iff.mpr
    refine ⟨s.continuous, ?_⟩
    exact s.continuous.inv₀ hs
  obtain ⟨L, hL, he⟩ := logarithm hg
  let F : C(Triangle, ℂ) := ⟨L, hL⟩
  have hface (i : Fin 3) (t : I) : (Exp (face i F t)).val = face i s t := by
    exact congrArg Units.val (he _)
  apply (Int.cast_injective : Function.Injective (fun m : ℤ ↦ (m : ℂ)))
  simp only [Int.cast_add, Int.cast_sub]
  rw [cast_turn (face 0 F).continuous (hface 0),
    cast_turn (face 1 F).continuous (hface 1),
    cast_turn (face 2 F).continuous (hface 2)]
  simp only [face_zero, face_one]
  norm_num [Fin.succAbove]
  ring

end ComplexGeometry.Singular.Winding
