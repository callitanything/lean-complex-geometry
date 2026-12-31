module

public import ComplexGeometry.Manifold.Hermitian.Adjoint
public import ANNS.ChapterIII.FourKahlerIdentities

/-!
# The Kähler identities

On a Kähler manifold `[Λ, ∂̄] = -i ∂*` and `[Λ, ∂] = i ∂̄*`, where `*` denotes the formal adjoints.
Hence the Laplacians of `∂` and `∂̄` agree and the Laplacian of `d` is twice each of them.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

section Algebra

variable {R : Type} [Ring R] [Algebra ℂ R] {a b a' b' l : R}

/-- If `b` has square zero and `a'` is given by the commutator of `b` with `l`, then `b` and `a'`
anticommute. -/
theorem adjoint_anticomm (hb : b * b = 0) (h : l * b - b * l = (-Complex.I) • a') :
    b * a' + a' * b = 0 := by
  have ha : a' = Complex.I • (l * b - b * l) := by
    rw [h, smul_smul]
    simp
  have hc : b * (l * b - b * l) + (l * b - b * l) * b = 0 := by
    calc _ = l * (b * b) - b * b * l := by noncomm_ring
      _ = 0 := by rw [hb, mul_zero, zero_mul, sub_zero]
  rw [ha, mul_smul_comm, smul_mul_assoc, ← smul_add, hc, smul_zero]

/-- The Laplacian of `a + b` is twice that of `b`, if `a` and `b` have square zero, their adjoints
are given by the commutators with `l`, and the Laplacians of `a` and `b` agree. -/
theorem laplacian_algebra (ha : a * a = 0) (hb : b * b = 0)
    (h₂ : l * b - b * l = (-Complex.I) • a') (h₄ : l * a - a * l = Complex.I • b')
    (hz : b * b' + b' * b = a * a' + a' * a) :
    (a + b) * (a' + b') + (a' + b') * (a + b) = (2 : ℂ) • (b * b' + b' * b) := by
  have hb' : b' = (-Complex.I) • (l * a - a * l) := by
    rw [h₄, smul_smul]
    simp
  have hc : a * (l * a - a * l) + (l * a - a * l) * a = 0 := by
    calc _ = l * (a * a) - a * a * l := by noncomm_ring
      _ = 0 := by rw [ha, mul_zero, zero_mul, sub_zero]
  have h₁ : a * b' + b' * a = 0 := by
    rw [hb', mul_smul_comm, smul_mul_assoc, ← smul_add, hc, smul_zero]
  have h₃ : b * a' + a' * b = 0 := adjoint_anticomm hb h₂
  calc _ = (a * a' + a' * a) + (b * b' + b' * b) + (a * b' + b' * a) + (b * a' + a' * b) := by
        noncomm_ring
    _ = _ := by rw [h₁, h₃, add_zero, add_zero, ← hz, two_smul]

theorem curvature_term {w : R} (hw : w = 0) :
    (Complex.I • w) * l - l * (Complex.I • w) = 0 := by
  rw [hw, smul_zero, zero_mul, mul_zero, sub_zero]

end Algebra

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q k l : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

section Kahler

theorem hol_val (v : (trivialData E M e).MixedForm ⊤) (x : M) :
    (Hodge.hol (constantMetric E M e) ⊤ v).val ⟨pointDisplay e x, le_top⟩ 0 =
      onForms (pointDisplay e x).domain .hol (v.val ⟨pointDisplay e x, le_top⟩ 0) := by
  change holOp ((constantMetric E M e).Γ (pointDisplay e x)) _ 0 = _
  rw [constantMetric_Γ, holOp_apply, Matrix.zero_mulVec, add_zero]
  rfl

/-- The operators `∂` and `∂̄` anticommute on coordinates of mixed type. -/
theorem hol_anti : Hodge.hol (constantMetric E M e) ⊤ * Hodge.anti (trivialData E M e) ⊤ +
    Hodge.anti (trivialData E M e) ⊤ * Hodge.hol (constantMetric E M e) ⊤ = 0 := by
  refine LinearMap.ext fun v ↦ mixedPoint_ext e fun x ↦ ?_
  let D : Opens (H n) := (pointDisplay e x).domain
  let w : Local D := v.val ⟨pointDisplay e x, le_top⟩ 0
  have h₁ : (Hodge.hol (constantMetric E M e) ⊤ (Hodge.anti (trivialData E M e) ⊤ v)).val
      ⟨pointDisplay e x, le_top⟩ 0 = onForms D .hol (onForms D .anti w) := hol_val e _ x
  have h₂ : (Hodge.anti (trivialData E M e) ⊤ (Hodge.hol (constantMetric E M e) ⊤ v)).val
      ⟨pointDisplay e x, le_top⟩ 0 = onForms D .anti (onForms D .hol w) :=
    congrArg (onForms D .anti) (hol_val e v x)
  change evaluate (n := n) D (e (chartAt E x x)) (_ + _) = evaluate (n := n) D _ 0
  exact congrArg _ ((congrArg₂ (· + ·) h₁ h₂).trans (mixed_forms D w))

theorem exists_typed_coordinates {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType J₀ p q) :
    ∃ v : (trivialData E M e).Form ⊤ p q,
      totalCoordinates e k φ = (trivialData E M e).asMixed ⊤ p q v := by
  obtain rfl := hφ.add_eq
  exact ⟨_, totalCoordinates_typed e ⟨φ, hφ⟩⟩

theorem lowerE_one (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e 1 φ) = 0 := by
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ ∘ₗ totalCoordinates e 1)
    (f' := 0) fun p q φ hφ ↦ ?_) φ
  have hd := hφ.add_eq
  obtain ⟨v, hv⟩ := exists_typed_coordinates e hφ
  change Hodge.lowerE _ _ _ (totalCoordinates e 1 φ) = 0
  rw [hv]
  exact Hodge.lower_zero (g.toFundamental e) (p := p) (q := q) v.property.2 (by omega)

/-- The curvature of the constant metric is zero, so for a Kähler metric the Laplacians of `∂̄` and
`∂` agree on coordinates. -/
theorem box_eq (hg : (g.toFundamental e).Kahler) :
    Hodge.box (g.toFundamental e) (constantMetric E M e) ⊤ =
      Hodge.boxPrime (g.toFundamental e) (constantMetric E M e) ⊤ := by
  have h₀ : ((constantMetric E M e).Θ ⊤).wedge = 0 := by
    rw [Hodge.curvature_bracket, hol_anti]
  exact (Hodge.formula_177 _ _ hg ⊤).trans
    ((congrArg (Hodge.boxPrime (g.toFundamental e) (constantMetric E M e) ⊤ + ·)
      (curvature_term h₀)).trans (add_zero _))

/-- For a Kähler metric the Laplacian of `d` is twice the Laplacian of `∂̄`, on coordinates. -/
theorem laplacian_eq (hg : (g.toFundamental e).Kahler) :
    let D := Hodge.hol (constantMetric E M e) ⊤ + Hodge.anti (trivialData E M e) ⊤
    let D' := Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ +
      Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤
    D * D' + D' * D = (2 : ℂ) • Hodge.box (g.toFundamental e) (constantMetric E M e) ⊤ := by
  obtain ⟨-, h₂, -, h₄⟩ := Hodge.formula_179 (g.toFundamental e) (constantMetric E M e) hg ⊤
  have hz : Hodge.anti (trivialData E M e) ⊤ *
        Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤ +
      Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤ *
        Hodge.anti (trivialData E M e) ⊤ =
      Hodge.hol (constantMetric E M e) ⊤ *
        Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ +
      Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ *
        Hodge.hol (constantMetric E M e) ⊤ := g.box_eq e hg
  exact laplacian_algebra (R := Module.End ℂ ((trivialData E M e).MixedForm ⊤))
    (a := Hodge.hol (constantMetric E M e) ⊤) (b := Hodge.anti (trivialData E M e) ⊤)
    (a' := Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤)
    (b' := Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤)
    (l := Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤)
    (Hodge.hol_square (constantMetric E M e) ⊤)
    (Hodge.anti_square (trivialData E M e) ⊤) h₂ h₄ hz

variable {g} (hg : g.IsKahler)

include hg in
/-- **The Kähler identity `[Λ, ∂̄] = -i ∂*`**, on forms of degree at least two. -/
theorem lefschetzAdjoint_delBar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.lefschetzAdjoint e ((J₀).delBar φ) - (J₀).delBar (g.lefschetzAdjoint e φ) =
      (-Complex.I) • g.delStar e φ := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
    ((g.isKahler_iff e).mp hg) ⊤).2.1 (totalCoordinates e (k + 2) φ)
  rw [LinearMap.map_sub, LinearMap.map_smul, totalCoordinates_delBar, lefschetzAdjoint,
    lefschetzAdjoint, delStar, totalCoordinates_descend, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_delBar]
  exact h

include hg in
/-- The Kähler identity `Λ∂̄ = -i ∂*` on one-forms, where `Λ` vanishes. -/
theorem lefschetzAdjoint_delBar_one (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    g.lefschetzAdjoint e (k := 0) ((J₀).delBar φ) = (-Complex.I) • g.delStar e φ := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
    ((g.isKahler_iff e).mp hg) ⊤).2.1 (totalCoordinates e 1 φ)
  have h₀ := g.lowerE_one e φ
  rw [LinearMap.map_smul, lefschetzAdjoint, delStar, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_delBar]
  refine Eq.trans ?_ h
  change _ = Hodge.lowerE _ _ _ (Hodge.anti _ _ (totalCoordinates e 1 φ)) -
    Hodge.anti _ _ (Hodge.lowerE _ _ _ (totalCoordinates e 1 φ))
  rw [h₀, map_zero, sub_zero]

include hg in
/-- **The Kähler identity `[Λ, ∂] = i ∂̄*`**, on forms of degree at least two. -/
theorem lefschetzAdjoint_del (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.lefschetzAdjoint e ((J₀).del φ) - (J₀).del (g.lefschetzAdjoint e φ) =
      Complex.I • g.delBarStar e φ := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
    ((g.isKahler_iff e).mp hg) ⊤).2.2.2 (totalCoordinates e (k + 2) φ)
  rw [LinearMap.map_sub, LinearMap.map_smul, totalCoordinates_del, lefschetzAdjoint,
    lefschetzAdjoint, delBarStar, totalCoordinates_descend, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_del]
  exact h

include hg in
/-- **The Laplacian of `d` is twice the Laplacian of `∂̄`**, on forms of positive degree. -/
theorem laplacian_eq_two_delBar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.extDerivStar e φ) +
        g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) φ) =
      (2 : ℂ) • ((J₀).delBar (g.delBarStar e φ) + g.delBarStar e ((J₀).delBar φ)) := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (g.laplacian_eq e ((g.isKahler_iff e).mp hg))
    (totalCoordinates e (k + 1) φ)
  rw [LinearMap.map_add, totalCoordinates_mextDeriv, totalCoordinates_extDerivStar,
    totalCoordinates_extDerivStar, totalCoordinates_mextDeriv, LinearMap.map_smul,
    LinearMap.map_add, totalCoordinates_delBar, delBarStar, delBarStar, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_delBar]
  exact h

include hg in
/-- **The Laplacians of `∂` and `∂̄` agree**, on forms of positive degree. -/
theorem laplacian_del_eq_delBar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    (J₀).del (g.delStar e φ) + g.delStar e ((J₀).del φ) =
      (J₀).delBar (g.delBarStar e φ) + g.delBarStar e ((J₀).delBar φ) := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (g.box_eq e ((g.isKahler_iff e).mp hg))
    (totalCoordinates e (k + 1) φ)
  rw [LinearMap.map_add, LinearMap.map_add, totalCoordinates_del, totalCoordinates_delBar, delStar,
    delStar, delBarStar, delBarStar, totalCoordinates_descend, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_descend, totalCoordinates_del,
    totalCoordinates_delBar]
  exact h.symm

include hg in
/-- The Kähler identity `Λ∂ = i ∂̄*` on one-forms, where `Λ` vanishes. -/
theorem lefschetzAdjoint_del_one (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    g.lefschetzAdjoint e (k := 0) ((J₀).del φ) = Complex.I • g.delBarStar e φ := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
    ((g.isKahler_iff e).mp hg) ⊤).2.2.2 (totalCoordinates e 1 φ)
  have h₀ := g.lowerE_one e φ
  rw [LinearMap.map_smul, lefschetzAdjoint, delBarStar, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_del]
  refine Eq.trans ?_ h
  change _ = Hodge.lowerE _ _ _ (Hodge.hol _ _ (totalCoordinates e 1 φ)) -
    Hodge.hol _ _ (Hodge.lowerE _ _ _ (totalCoordinates e 1 φ))
  rw [h₀, map_zero, sub_zero]

theorem holDag_function (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e 0 f) = 0 := by
  obtain ⟨v, hv⟩ := exists_typed_coordinates e (TauCeti.SmoothForm.isOfType_zero_zero f J₀)
  rw [hv]
  exact Hodge.holDag_zero (g.toFundamental e) (q := 0) v.property.2

theorem antiDag_function (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤ (totalCoordinates e 0 f) = 0 := by
  obtain ⟨v, hv⟩ := exists_typed_coordinates e (TauCeti.SmoothForm.isOfType_zero_zero f J₀)
  rw [hv]
  exact Hodge.antiDag_zero (g.toFundamental e) (constantMetric E M e) (p := 0) v.property.2

include hg in
/-- **The Laplacian of `d` is twice the Laplacian of `∂̄`**, on functions. -/
theorem laplacian_eq_two_delBar_function (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f) =
      (2 : ℂ) • g.delBarStar e ((J₀).delBar f) := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (g.laplacian_eq e ((g.isKahler_iff e).mp hg))
    (totalCoordinates e 0 f)
  rw [totalCoordinates_extDerivStar, totalCoordinates_mextDeriv, LinearMap.map_smul, delBarStar,
    totalCoordinates_descend, totalCoordinates_delBar]
  have hu := g.holDag_function e f
  have hv := g.antiDag_function e f
  generalize totalCoordinates e 0 f = u at h hu hv ⊢
  have h₁ : (Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ +
      Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤) u = 0 := by
    rw [LinearMap.add_apply, hu, hv, add_zero]
  have h₂ : Hodge.box (g.toFundamental e) (constantMetric E M e) ⊤ u =
      Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤
        (Hodge.anti (trivialData E M e) ⊤ u) := by
    refine (Hodge.formula_176 (g.toFundamental e) (constantMetric E M e) u).1.trans ?_
    rw [hv, LinearMap.map_zero, zero_add]
  rw [LinearMap.smul_apply, h₂] at h
  refine Eq.trans ?_ h
  have h₃ : (Hodge.hol (constantMetric E M e) ⊤ + Hodge.anti (trivialData E M e) ⊤)
      ((Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ +
        Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤) u) = 0 := by
    rw [h₁, LinearMap.map_zero]
  exact (zero_add _).symm.trans (congrArg (· + _) h₃.symm)

private theorem eq_of_I_smul {V : Type} [AddCommGroup V] [Module ℂ V] {a b : V}
    (h : Complex.I • a + (-Complex.I) • b = 0) : b = a := by
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub] at h
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)).symm

include hg in
/-- **The Laplacians of `∂` and `∂̄` agree**, on functions. -/
theorem laplacian_del_eq_delBar_function
    (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    g.delStar e ((J₀).del f) = g.delBarStar e ((J₀).delBar f) := by
  have h₁ := lefschetzAdjoint_delBar_one e hg ((J₀).del f)
  have h₂ := lefschetzAdjoint_del_one e hg ((J₀).delBar f)
  have h := del_delBar_add_delBar_del f
  have hs : g.lefschetzAdjoint e (k := 0) ((J₀).del ((J₀).delBar f)) +
      g.lefschetzAdjoint e (k := 0) ((J₀).delBar ((J₀).del f)) = 0 := by
    rw [← LinearMap.map_add]
    exact (congrArg (g.lefschetzAdjoint e (k := 0)) h).trans (LinearMap.map_zero _)
  rw [h₁, h₂] at hs
  exact eq_of_I_smul hs

end Kahler

end ComplexGeometry.HermitianMetric
