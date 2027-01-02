module

import ComplexGeometry.Manifold.Hermitian.Hodge
import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct
public import ComplexGeometry.Manifold.Hermitian.HarmonicForms
import ComplexGeometry.Manifold.Hermitian.KahlerIdentities
import ComplexGeometry.Manifold.Hermitian.Operators
import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential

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

private theorem apply_right_of_commutator (h : A * B - B * A = c • C) (hA : A v = 0) (hC : C v = 0) :
    A (B v) = 0 := by
  have h₁ : A (B v) - B (A v) = c • C v := LinearMap.congr_fun h v
  rwa [hA, hC, map_zero, sub_zero, smul_zero] at h₁

private theorem apply_left_of_commutator (h : A * B - B * A = c • C) (hB : B v = 0) (hC : C v = 0) :
    B (A v) = 0 := by
  have h₁ : A (B v) - B (A v) = c • C v := LinearMap.congr_fun h v
  rwa [hB, hC, map_zero, zero_sub, smul_zero, neg_eq_zero] at h₁

end Commutator

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : HermitianMetric E M) {p q k : ℕ}

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The Lefschetz operator is also the product with the fundamental form on the right. -/
theorem lefschetz_eq_wedge (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.lefschetz φ = TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ
      g.complexFundamentalForm := by
  refine smoothForm_ext fun x t ↦ (g.lefschetz_apply φ x t).trans ?_
  rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.SmoothForm.coe_wedgeWith]
  refine Eq.symm ((TauCeti.RoughForm.wedgeWith_comm (k := k) (l := 2)
    (ContinuousLinearMap.mul ℝ ℂ) (fun a b ↦ mul_comm a b) φ.val
      g.complexFundamentalForm.val x t).trans ?_)
  rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The Lefschetz commutator on coordinates. -/
theorem commutator_coordinates (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤
        (Hodge.wedgeE g.toFundamental (trivialData E M 𝐞) ⊤ (totalCoordinates k φ)) -
      Hodge.wedgeE g.toFundamental (trivialData E M 𝐞) ⊤
        (Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤ (totalCoordinates k φ)) =
      ((𝐧 : ℂ) - k) • totalCoordinates k φ := by
  let U := Hodge.wedgeE g.toFundamental (trivialData E M 𝐞) ⊤
  let D := Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := (D ∘ₗ U - U ∘ₗ D) ∘ₗ totalCoordinates k)
    (f' := (((𝐧 : ℂ) - k) • (1 : Module.End ℂ ((trivialData E M 𝐞).MixedForm ⊤))) ∘ₗ
      totalCoordinates k) fun p q φ hφ ↦ ?_) φ
  obtain rfl := hφ.add_eq
  let φ₀ : typedForms E M p q := ⟨φ, hφ⟩
  have h₀ : totalCoordinates (p + q) φ = mixedCoordinates p q φ₀ := totalCoordinates_typed φ₀
  change D (U (totalCoordinates (p + q) φ)) - U (D (totalCoordinates (p + q) φ)) =
    ((𝐧 : ℂ) - (p + q : ℕ)) • totalCoordinates (p + q) φ
  refine mixedPoint_ext fun x ↦ ?_
  have hu (v : (trivialData E M 𝐞).MixedForm ⊤) : mixedPoint (U v) x =
      wedgeOp ((g.toFundamental).val x) (mixedPoint v x) := g.mixedPoint_symbol Natural.up v x
  have hd (v : (trivialData E M 𝐞).MixedForm ⊤) : mixedPoint (D v) x =
      lower ((g.toFundamental).val x) (mixedPoint v x) := g.mixedPoint_symbol Natural.down v x
  have ht : ofType p q (mixedPoint (totalCoordinates (p + q) φ) x) := by
    rw [h₀, mixedPoint_mixedCoordinates]
    exact Form.point_degree _ (pointDisplay 𝐞 x) (mem_pointDisplay 𝐞 (mem_chart_source E x))
      trivial 0
  have h := Lefschetz.commutator ((g.toFundamental).property.1 x) ht
  rw [← hu, ← hd, ← hd, ← hu] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact map_sub (Bidegree.evaluate (n := 𝐧) _ _) _ _
  · rw [Nat.cast_add, ← sub_sub]
    exact (mixedPoint_smul _ _ x).symm

/-- **The Lefschetz commutator** `ΛL - LΛ = n - k` on smooth forms of degree `k + 2`. -/
theorem lefschetz_commutator (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.lefschetzAdjoint (g.lefschetz φ) - g.lefschetz (g.lefschetzAdjoint φ) =
      ((𝐧 : ℂ) - (k + 2 : ℕ)) • φ := by
  refine totalCoordinates_injective ?_
  rw [LinearMap.map_sub, LinearMap.map_smul, ← commutator_coordinates g φ, lefschetzAdjoint,
    lefschetzAdjoint, lefschetz, lefschetz, totalCoordinates_descend, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_descend]

/-- The Lefschetz commutator in degrees zero and one, where the term `LΛ` is absent because `Λ` is
defined only from degree two on. -/
theorem lefschetz_commutator_low (hk : k < 2) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.lefschetzAdjoint (g.lefschetz φ) = ((𝐧 : ℂ) - k) • φ := by
  refine totalCoordinates_injective ?_
  have h₀ : Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤
      (totalCoordinates k φ) = 0 := by
    refine LinearMap.congr_fun (linearMap_ext_typed
      (f := Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤ ∘ₗ totalCoordinates k)
      (f' := 0) fun p q φ hφ ↦ ?_) φ
    have hd := hφ.add_eq
    obtain ⟨v, hv⟩ := exists_typed_coordinates hφ
    change Hodge.lowerE _ _ _ (totalCoordinates k φ) = 0
    rw [hv]
    exact Hodge.lower_zero g.toFundamental (p := p) (q := q) v.property.2 (by omega)
  have h := commutator_coordinates g φ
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
    (hφ : φ ∈ complexClosedForms E M k) : g.lefschetz φ ∈ complexClosedForms E M (k + 2) := by
  rw [lefschetz_eq_wedge]
  exact (complexClosedWedge ⟨φ, hφ⟩ hg.closedForm).property

variable [CompactSpace M] [T2Space M]

/-- For a Kähler metric `L` preserves exact forms. -/
theorem lefschetz_mem_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ ∈ complexExactForms E M k) : g.lefschetz φ ∈ complexExactForms E M (k + 2) := by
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
theorem harmonic_coordinates {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ ∈ g.harmonic k) :
    Hodge.hol (constantMetric E M) ⊤ (totalCoordinates k φ) = 0 ∧
    Hodge.anti (trivialData E M 𝐞) ⊤ (totalCoordinates k φ) = 0 ∧
    Hodge.holDag g.toFundamental (trivialData E M 𝐞) ⊤ (totalCoordinates k φ) = 0 ∧
    Hodge.antiDag g.toFundamental (constantMetric E M) ⊤ (totalCoordinates k φ) = 0 := by
  have hd : (J₀).del φ + (J₀).delBar φ = 0 := by
    rw [← mextDerivₗ_eq_del_add_delBar]
    exact g.harmonic_le_closed hφ
  cases k with
  | zero =>
    let φ₀ : typedForms E M 0 0 := ⟨φ, TauCeti.SmoothForm.isOfType_zero_zero φ J₀⟩
    have hb : (J₀).delBar φ = 0 := congrArg Subtype.val (typedDelBar_of_closed (φ := φ₀) hφ)
    have ha : (J₀).del φ = 0 := by rwa [hb, add_zero] at hd
    have hv : (trivialData E M 𝐞).ofDegree 0 0 (totalCoordinates 0 φ).val := by
      rw [show totalCoordinates 0 φ = _ from totalCoordinates_typed φ₀]
      exact ((formEquiv 𝐞 0 0).symm φ₀).property.2
    refine ⟨?_, ?_, Hodge.holDag_zero _ hv, Hodge.antiDag_zero _ _ hv⟩
    · rw [← totalCoordinates_del, ha, LinearMap.map_zero]
    · rw [← totalCoordinates_delBar, hb, LinearMap.map_zero]
  | succ k =>
    obtain ⟨h₁, h₂⟩ := (g.mem_harmonic_succ).mp hφ
    have hl := laplacian_eq_two_delBar hg φ
    rw [h₁, h₂, LinearMap.map_zero, LinearMap.map_zero, add_zero] at hl
    have hb := (smul_eq_zero.mp hl.symm).resolve_left two_ne_zero
    have ha := (laplacian_del_eq_delBar hg φ).trans hb
    obtain ⟨b₁, b₂⟩ := g.adjoint_eq_zero_of_laplacian (d := (J₀).delBar) (d' := (J₀).delBar)
      (g.formInner_delBar) (g.formInner_delBar) hb
    obtain ⟨a₁, a₂⟩ := g.adjoint_eq_zero_of_laplacian (d := (J₀).del) (d' := (J₀).del)
      (g.formInner_del) (g.formInner_del) ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← totalCoordinates_del, a₂, LinearMap.map_zero]
    · rw [← totalCoordinates_delBar, b₂, LinearMap.map_zero]
    · have h := congrArg (totalCoordinates k) a₁
      rwa [delStar, totalCoordinates_descend, LinearMap.map_zero] at h
    · have h := congrArg (totalCoordinates k) b₁
      rwa [delBarStar, totalCoordinates_descend, LinearMap.map_zero] at h

/-- **`L` preserves harmonic forms** on a compact Kähler manifold. -/
theorem lefschetz_mem_harmonic {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ ∈ g.harmonic k) :
    g.lefschetz φ ∈ g.harmonic (k + 2) := by
  refine (g.mem_harmonic_succ).mpr ⟨lefschetz_mem_closed hg (g.harmonic_le_closed hφ), ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := harmonic_coordinates hg hφ
  obtain ⟨i₁, -, i₃, -⟩ := Hodge.formula_179 g.toFundamental (constantMetric E M)
    ((g.isKahler_iff).mp hg) ⊤
  refine totalCoordinates_injective ?_
  rw [totalCoordinates_extDerivStar, lefschetz, totalCoordinates_descend, LinearMap.map_zero]
  exact (congrArg₂ (· + ·) (apply_right_of_commutator i₃ h₃ h₂)
    (apply_right_of_commutator i₁ h₄ h₁)).trans (add_zero 0)

/-- **`Λ` preserves harmonic forms** on a compact Kähler manifold. -/
theorem lefschetzAdjoint_mem_harmonic {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ ∈ g.harmonic (k + 2)) : g.lefschetzAdjoint φ ∈ g.harmonic k := by
  have hd : TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.lefschetzAdjoint φ) = 0 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := harmonic_coordinates hg hφ
    obtain ⟨-, i₂, -, i₄⟩ := Hodge.formula_179 g.toFundamental (constantMetric E M)
      ((g.isKahler_iff).mp hg) ⊤
    refine totalCoordinates_injective ?_
    rw [totalCoordinates_mextDeriv, lefschetzAdjoint, totalCoordinates_descend, LinearMap.map_zero]
    exact (congrArg₂ (· + ·) (apply_left_of_commutator i₄ h₁ h₄)
      (apply_left_of_commutator i₂ h₂ h₃)).trans (add_zero 0)
  cases k with
  | zero => exact hd
  | succ k =>
    refine (g.mem_harmonic_succ).mpr ⟨hd, g.formInner_ext fun ψ ↦ ?_⟩
    obtain ⟨χ, hχ⟩ := lefschetz_mem_exact hg (k := k + 1) (φ := complexExtDeriv E M k ψ) ⟨ψ, rfl⟩
    rw [← formInner_mextDeriv, ← formInner_lefschetz, formInner_zero_right]
    refine (congrArg (fun u ↦ g.formInner u φ) hχ.symm).trans ?_
    refine (g.formInner_mextDeriv χ φ).trans ?_
    rw [((g.mem_harmonic_succ).mp hφ).2, formInner_zero_right]

end Kahler

end ComplexGeometry.HermitianMetric
