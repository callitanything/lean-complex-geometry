module

public import ComplexGeometry.Manifold.Hermitian.HodgeDecomposition
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct

/-!
# The Lefschetz operators on harmonic forms

The commutator of the Lefschetz operator `L` and its adjoint `Λ` is `n - k` on smooth forms of
degree `k`. On a compact Kähler manifold of dimension `n` both operators preserve harmonic forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.Bidegree.Frame
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison ComplexGeometry.Singular
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

section Commutator

variable {W : Type} [AddCommGroup W] [Module ℂ W] {A B C : Module.End ℂ W} {c : ℂ} {v : W}

theorem apply_right_of_commutator (h : A * B - B * A = c • C) (hA : A v = 0) (hC : C v = 0) :
    A (B v) = 0 := by
  have h₁ : A (B v) - B (A v) = c • C v := LinearMap.congr_fun h v
  rwa [hA, hC, map_zero, sub_zero, smul_zero] at h₁

theorem apply_left_of_commutator (h : A * B - B * A = c • C) (hB : B v = 0) (hC : C v = 0) :
    B (A v) = 0 := by
  have h₁ : A (B v) - B (A v) = c • C v := LinearMap.congr_fun h v
  rwa [hB, hC, map_zero, zero_sub, smul_zero, neg_eq_zero] at h₁

end Commutator

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The Lefschetz operator is also the product with the fundamental form on the right. -/
theorem lefschetz_eq_wedge (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.lefschetz e φ = TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ
      g.complexFundamentalForm := by
  refine smoothForm_ext fun x t ↦ (g.lefschetz_apply e φ x t).trans ?_
  rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.SmoothForm.coe_wedgeWith]
  refine Eq.symm ((TauCeti.RoughForm.wedgeWith_comm (k := k) (l := 2)
    (ContinuousLinearMap.mul ℝ ℂ) (fun a b ↦ mul_comm a b) φ.val
      g.complexFundamentalForm.val x t).trans ?_)
  rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The Lefschetz commutator on coordinates. -/
theorem commutator_coordinates (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤
        (Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e k φ)) -
      Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤
        (Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e k φ)) =
      ((n : ℂ) - k) • totalCoordinates e k φ := by
  let U := Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤
  let D := Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := (D ∘ₗ U - U ∘ₗ D) ∘ₗ totalCoordinates e k)
    (f' := (((n : ℂ) - k) • (1 : Module.End ℂ ((trivialData E M e).MixedForm ⊤))) ∘ₗ
      totalCoordinates e k) fun p q φ hφ ↦ ?_) φ
  obtain rfl := hφ.add_eq
  let φ₀ : typedForms E M p q := ⟨φ, hφ⟩
  have h₀ : totalCoordinates e (p + q) φ = mixedCoordinates e p q φ₀ := totalCoordinates_typed e φ₀
  change D (U (totalCoordinates e (p + q) φ)) - U (D (totalCoordinates e (p + q) φ)) =
    ((n : ℂ) - (p + q : ℕ)) • totalCoordinates e (p + q) φ
  refine mixedPoint_ext e fun x ↦ ?_
  have hu (v : (trivialData E M e).MixedForm ⊤) : mixedPoint e (U v) x =
      wedgeOp ((g.toFundamental e).val x) (mixedPoint e v x) := g.mixedPoint_symbol e Natural.up v x
  have hd (v : (trivialData E M e).MixedForm ⊤) : mixedPoint e (D v) x =
      lower ((g.toFundamental e).val x) (mixedPoint e v x) := g.mixedPoint_symbol e Natural.down v x
  have ht : ofType p q (mixedPoint e (totalCoordinates e (p + q) φ) x) := by
    rw [h₀, mixedPoint_mixedCoordinates]
    exact Form.point_degree _ (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x))
      trivial 0
  have h := Lefschetz.commutator ((g.toFundamental e).property.1 x) ht
  rw [← hu, ← hd, ← hd, ← hu] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact map_sub (Bidegree.evaluate (n := n) _ _) _ _
  · rw [Nat.cast_add, ← sub_sub]
    exact (mixedPoint_smul e _ _ x).symm

/-- **The Lefschetz commutator** `ΛL - LΛ = n - k` on smooth forms of degree `k + 2`. -/
theorem lefschetz_commutator (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.lefschetzAdjoint e (g.lefschetz e φ) - g.lefschetz e (g.lefschetzAdjoint e φ) =
      ((n : ℂ) - (k + 2 : ℕ)) • φ := by
  refine totalCoordinates_injective e ?_
  rw [LinearMap.map_sub, LinearMap.map_smul, ← commutator_coordinates e g φ, lefschetzAdjoint,
    lefschetzAdjoint, lefschetz, lefschetz, totalCoordinates_descend, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_descend]

/-- The Lefschetz commutator in degrees zero and one, where the term `LΛ` is absent because `Λ` is
defined only from degree two on. -/
theorem lefschetz_commutator_low (hk : k < 2) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.lefschetzAdjoint e (g.lefschetz e φ) = ((n : ℂ) - k) • φ := by
  refine totalCoordinates_injective e ?_
  have h₀ : Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤
      (totalCoordinates e k φ) = 0 := by
    refine LinearMap.congr_fun (linearMap_ext_typed
      (f := Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ ∘ₗ totalCoordinates e k)
      (f' := 0) fun p q φ hφ ↦ ?_) φ
    have hd := hφ.add_eq
    obtain ⟨v, hv⟩ := exists_typed_coordinates e hφ
    change Hodge.lowerE _ _ _ (totalCoordinates e k φ) = 0
    rw [hv]
    exact Hodge.lower_zero (g.toFundamental e) (p := p) (q := q) v.property.2 (by omega)
  have h := commutator_coordinates e g φ
  rw [h₀, LinearMap.map_zero, sub_zero] at h
  rw [LinearMap.map_smul, ← h, lefschetzAdjoint, lefschetz, totalCoordinates_descend,
    totalCoordinates_descend]

section Kahler

variable {g} (hg : g.IsKahler)
include hg

/-- The fundamental form of a Kähler metric as a closed form with complex values. -/
def IsKahler.closedForm : complexClosedForms E M 2 :=
  ⟨g.complexFundamentalForm, by
    refine g.mextDeriv_complexFundamentalForm.trans ?_
    rw [show TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.fundamentalForm = 0 from hg, map_zero]⟩

/-- For a Kähler metric `L` preserves closed forms. -/
theorem lefschetz_mem_closed {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ ∈ complexClosedForms E M k) : g.lefschetz e φ ∈ complexClosedForms E M (k + 2) := by
  rw [lefschetz_eq_wedge]
  exact (complexClosedWedge ⟨φ, hφ⟩ hg.closedForm).property

variable [CompactSpace M] [T2Space M]

/-- For a Kähler metric `L` preserves exact forms. -/
theorem lefschetz_mem_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ ∈ complexExactForms E M k) : g.lefschetz e φ ∈ complexExactForms E M (k + 2) := by
  have hc : φ ∈ complexClosedForms E M k := by
    cases k with
    | zero =>
      rw [show φ = 0 from hφ]
      exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨α, rfl⟩ := hφ
      exact LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) k) α
  have h := complexDeRhamProduct_mk ⟨φ, hc⟩ hg.closedForm
  have h₀ : (Submodule.Quotient.mk ⟨φ, hc⟩ : ComplexDeRham E M k) = 0 :=
    deRhamClass_eq_zero_iff.mpr hφ
  rw [h₀, map_zero] at h
  rw [lefschetz_eq_wedge]
  exact deRhamClass_eq_zero_iff.mp h.symm

/-- A harmonic form on a compact Kähler manifold is killed by `∂`, by `∂̄` and by their adjoints. -/
theorem harmonic_coordinates {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ ∈ g.harmonic e k) :
    Hodge.hol (constantMetric E M e) ⊤ (totalCoordinates e k φ) = 0 ∧
    Hodge.anti (trivialData E M e) ⊤ (totalCoordinates e k φ) = 0 ∧
    Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e k φ) = 0 ∧
    Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤ (totalCoordinates e k φ) = 0 := by
  have hd : (J₀).del φ + (J₀).delBar φ = 0 := by
    rw [← mextDerivₗ_eq_del_add_delBar]
    exact g.harmonic_le_closed e hφ
  cases k with
  | zero =>
    let φ₀ : typedForms E M 0 0 := ⟨φ, TauCeti.SmoothForm.isOfType_zero_zero φ J₀⟩
    have hb : (J₀).delBar φ = 0 := congrArg Subtype.val (typedDelBar_of_closed (φ := φ₀) hφ)
    have ha : (J₀).del φ = 0 := by rwa [hb, add_zero] at hd
    have hv : (trivialData E M e).ofDegree 0 0 (totalCoordinates e 0 φ).val := by
      rw [show totalCoordinates e 0 φ = _ from totalCoordinates_typed e φ₀]
      exact ((formEquiv e 0 0).symm φ₀).property.2
    refine ⟨?_, ?_, Hodge.holDag_zero _ hv, Hodge.antiDag_zero _ _ hv⟩
    · rw [← totalCoordinates_del, ha, LinearMap.map_zero]
    · rw [← totalCoordinates_delBar, hb, LinearMap.map_zero]
  | succ k =>
    obtain ⟨h₁, h₂⟩ := (g.mem_harmonic_succ e).mp hφ
    have hl := laplacian_eq_two_delBar e hg φ
    rw [h₁, h₂, LinearMap.map_zero, LinearMap.map_zero, add_zero] at hl
    have hb := (smul_eq_zero.mp hl.symm).resolve_left two_ne_zero
    have ha := (laplacian_del_eq_delBar e hg φ).trans hb
    obtain ⟨b₁, b₂⟩ := g.adjoint_eq_zero_of_laplacian e (d := (J₀).delBar) (d' := (J₀).delBar)
      (g.formInner_delBar e) (g.formInner_delBar e) hb
    obtain ⟨a₁, a₂⟩ := g.adjoint_eq_zero_of_laplacian e (d := (J₀).del) (d' := (J₀).del)
      (g.formInner_del e) (g.formInner_del e) ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← totalCoordinates_del, a₂, LinearMap.map_zero]
    · rw [← totalCoordinates_delBar, b₂, LinearMap.map_zero]
    · have h := congrArg (totalCoordinates e k) a₁
      rwa [delStar, totalCoordinates_descend, LinearMap.map_zero] at h
    · have h := congrArg (totalCoordinates e k) b₁
      rwa [delBarStar, totalCoordinates_descend, LinearMap.map_zero] at h

/-- **`L` preserves harmonic forms** on a compact Kähler manifold. -/
theorem lefschetz_mem_harmonic {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ ∈ g.harmonic e k) :
    g.lefschetz e φ ∈ g.harmonic e (k + 2) := by
  refine (g.mem_harmonic_succ e).mpr ⟨lefschetz_mem_closed e hg (g.harmonic_le_closed e hφ), ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := harmonic_coordinates e hg hφ
  obtain ⟨i₁, -, i₃, -⟩ := Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
    ((g.isKahler_iff e).mp hg) ⊤
  refine totalCoordinates_injective e ?_
  rw [totalCoordinates_extDerivStar, lefschetz, totalCoordinates_descend, LinearMap.map_zero]
  exact (congrArg₂ (· + ·) (apply_right_of_commutator i₃ h₃ h₂)
    (apply_right_of_commutator i₁ h₄ h₁)).trans (add_zero 0)

/-- **`Λ` preserves harmonic forms** on a compact Kähler manifold. -/
theorem lefschetzAdjoint_mem_harmonic {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ ∈ g.harmonic e (k + 2)) : g.lefschetzAdjoint e φ ∈ g.harmonic e k := by
  have hd : TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.lefschetzAdjoint e φ) = 0 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := harmonic_coordinates e hg hφ
    obtain ⟨-, i₂, -, i₄⟩ := Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
      ((g.isKahler_iff e).mp hg) ⊤
    refine totalCoordinates_injective e ?_
    rw [totalCoordinates_mextDeriv, lefschetzAdjoint, totalCoordinates_descend, LinearMap.map_zero]
    exact (congrArg₂ (· + ·) (apply_left_of_commutator i₄ h₁ h₄)
      (apply_left_of_commutator i₂ h₂ h₃)).trans (add_zero 0)
  cases k with
  | zero => exact hd
  | succ k =>
    refine (g.mem_harmonic_succ e).mpr ⟨hd, g.formInner_ext e fun ψ ↦ ?_⟩
    obtain ⟨χ, hχ⟩ := lefschetz_mem_exact e hg (k := k + 1) (φ := complexExtDeriv E M k ψ) ⟨ψ, rfl⟩
    rw [← formInner_mextDeriv, ← formInner_lefschetz, formInner_zero_right]
    refine (congrArg (fun u ↦ g.formInner e u φ) hχ.symm).trans ?_
    refine (g.formInner_mextDeriv e χ φ).trans ?_
    rw [((g.mem_harmonic_succ e).mp hφ).2, formInner_zero_right]

end Kahler

end ComplexGeometry.HermitianMetric
