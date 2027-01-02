module

import ComplexGeometry.Topology.Cohomology.DeRhamCup.Comparison
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ChainFunctional
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv

/-!
# Cocycles on smooth simplices

A function on smooth simplices of positive dimension with zero coboundary is the function given by
integration of a closed form, up to a coboundary. A closed form whose integrals are a coboundary is
exact. Both statements follow from the de Rham theorem.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits Simplicial SSet TauCeti HomologicalComplex
open scoped Manifold ContDiff

/-- The coboundary of a function on simplices. It is `differential A ℝ k` of the integral theory by
`differential_eq_faceSum`, written with real coefficients as for functionals on chains. -/
def faceSum {A : SSet.{0}} {k : ℕ} (v : A _⦋k⦌ → ℝ) (x : A _⦋k + 1⦌) : ℝ :=
  ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * v (A.δ j x)

variable {A B : SSet.{0}}

theorem faceSum_one (v : A _⦋0⦌ → ℝ) (x : A _⦋1⦌) : faceSum v x = v (A.δ 0 x) - v (A.δ 1 x) := by
  rw [faceSum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul]
  rfl

local notation "P" => ModuleCat.of ℝ ℝ

/-- A function on simplices with zero coboundary, as a cocycle. -/
def functionCocycle {k : ℕ} (v : A _⦋k⦌ → ℝ) (hv : faceSum v = 0) :
    ((A.chainComplex P).linearYonedaObj ℝ P).cycles k :=
  moduleCatCyclesMk _ (chainFunctional (𝟙 P) v) (k + 1) (CochainComplex.next ℕ k) (by
    refine (ChainComplex.linearYonedaObj_d_apply k (k + 1) _).trans ?_
    refine (d_chainFunctional (𝟙 P) v).trans ?_
    exact (congrArg _ hv).trans (chainFunctional_zero _))

theorem iCycles_functionCocycle {k : ℕ} (v : A _⦋k⦌ → ℝ) (hv : faceSum v = 0) :
    ((A.chainComplex P).linearYonedaObj ℝ P).iCycles k (functionCocycle v hv) =
      chainFunctional (𝟙 P) v := iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- Cohomologous functions differ by a coboundary. -/
theorem exists_faceSum_of_homologyπ_eq {k : ℕ} {v v' : A _⦋k + 1⦌ → ℝ} (hv : faceSum v = 0)
    (hv' : faceSum v' = 0)
    (h : ((A.chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1) (functionCocycle v hv) =
      ((A.chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1) (functionCocycle v' hv')) :
    ∃ w : A _⦋k⦌ → ℝ, ∀ x, v x - v' x = faceSum w x := by
  obtain ⟨y, hy⟩ := (moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ k) _ _).mp h
  rw [iCycles_functionCocycle, iCycles_functionCocycle] at hy
  let u : (A.chainComplex P).X k ⟶ P := y
  have hu : (A.chainComplex P).d (k + 1) k ≫ u =
      chainFunctional (𝟙 P) v - chainFunctional (𝟙 P) v' :=
    (ChainComplex.linearYonedaObj_d_apply k (k + 1) _).symm.trans hy
  let w (x : A _⦋k⦌) : ℝ := (A.ιChainComplex (R := P) x ≫ u).hom (1 : ℝ)
  have hw : u = chainFunctional (𝟙 P) w := by
    refine chainComplex_hom_ext fun x ↦ ?_
    rw [ι_chainFunctional]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (mul_one _).symm
  refine ⟨w, fun x ↦ ?_⟩
  rw [hw, d_chainFunctional] at hu
  have hx := congrArg (fun f ↦ (A.ιChainComplex (R := P) x ≫ f).hom (1 : ℝ)) hu
  simp only [Preadditive.comp_sub, ι_chainFunctional] at hx
  have h₁ : faceSum w x * 1 = v x * 1 - v' x * 1 := hx
  linarith

theorem homologyπ_functionCocycle_eq_zero {k : ℕ} {v : A _⦋k + 1⦌ → ℝ} (hv : faceSum v = 0)
    {w : A _⦋k⦌ → ℝ} (h : ∀ x, v x = faceSum w x) :
    ((A.chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1) (functionCocycle v hv) = 0 := by
  rw [← map_zero (((A.chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1)).hom]
  refine (moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ k) _ _).mpr
    ⟨chainFunctional (𝟙 P) w, ?_⟩
  rw [iCycles_functionCocycle, map_zero, sub_zero]
  refine (ChainComplex.linearYonedaObj_d_apply k (k + 1) _).trans ?_
  refine (d_chainFunctional (𝟙 P) w).trans ?_
  exact congrArg _ (funext fun x ↦ (h x).symm)

section Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Stokes' theorem for the function given by integration of a form. -/
theorem faceSum_integral_eq (α : SmoothForm I M ℝ k) (s : SmoothSimplex I M (k + 1)) :
    faceSum (A := (smoothSingularSubcomplex I M : SSet))
      (fun s : SmoothSimplex I M k ↦ s.integral α.val) s =
        s.integral (mextDerivₗ I k α).val := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have h := SmoothSimplex.integral_mextDeriv s (φ := α.val) (α.isSmoothForm.of_le (by simp))
  rw [← TauCeti.mextDerivₗ_apply] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The function given by integration of a closed form is a cocycle. -/
theorem faceSum_integral (σ : closedForms I M k) :
    faceSum (A := (smoothSingularSubcomplex I M : SSet))
      (fun s : SmoothSimplex I M k ↦ s.integral σ.val.val) = 0 := by
  funext s
  rw [faceSum_integral_eq, (mem_closedForms_iff_mextDerivₗ_eq_zero I σ.val).mp σ.property]
  exact SmoothSimplex.integral_zero s

/-- The de Rham theorem for smooth simplices. -/
theorem bijective_integration (k : ℕ) :
    Function.Bijective (deRhamCohomology.integration I M k) := by
  have h := (smoothSingularCohomologyIso I M P ℝ P k).toLinearEquiv.bijective.comp
    (bijective_deRhamHom I M k)
  have he : ⇑(deRhamCohomology.integration I M k) =
      (smoothSingularCohomologyIso I M P ℝ P k).toLinearEquiv ∘ deRhamHom I M k := by
    funext c
    refine (homologyMap_cochainComplexMap_deRhamHom I M k c).symm.trans ?_
    rw [← smoothSingularCohomologyIso_hom]
    rfl
  rw [he]
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem integration_mk_eq (σ : closedForms I M k) :
    deRhamCohomology.integration I M k (deRhamCohomology.mk I k σ) =
      (((smoothSingularSubcomplex I M : SSet).chainComplex P).linearYonedaObj ℝ P).homologyπ k
        (functionCocycle _ (faceSum_integral σ)) := by
  rw [deRhamCohomology.integration_mk]
  refine congrArg _ (moduleCat_iCycles_injective _ _ ?_)
  rw [iCycles_functionCocycle, iCycles_integrationCocycle]
  exact integrationCochain_eq_chainFunctional _

/-- **Every cocycle of positive degree on smooth simplices is the integral of a closed form plus a
coboundary.** -/
theorem exists_closedForm_of_faceSum_eq_zero {F : SmoothSimplex I M (k + 1) → ℝ}
    (hF : faceSum (A := (smoothSingularSubcomplex I M : SSet)) F = 0) :
    ∃ (σ : closedForms I M (k + 1)) (w : SmoothSimplex I M k → ℝ), ∀ s : SmoothSimplex I M (k + 1),
      F s = s.integral σ.val.val +
        faceSum (A := (smoothSingularSubcomplex I M : SSet)) w s := by
  obtain ⟨c, hc⟩ := (bijective_integration (I := I) (M := M) (k + 1)).surjective
    ((((smoothSingularSubcomplex I M : SSet).chainComplex P).linearYonedaObj ℝ P).homologyπ (k + 1)
      (functionCocycle F hF))
  obtain ⟨σ, rfl⟩ := deRhamCohomology.mk_surjective I (k + 1) c
  rw [integration_mk_eq] at hc
  obtain ⟨w, hw⟩ := exists_faceSum_of_homologyπ_eq hF (faceSum_integral σ) hc.symm
  exact ⟨σ, w, fun s ↦ eq_add_of_sub_eq' (hw s)⟩

/-- A closed form whose integrals are a coboundary is exact. -/
theorem exists_primitive_of_integral_eq_faceSum (σ : closedForms I M (k + 1))
    {w : SmoothSimplex I M k → ℝ} (h : ∀ s : SmoothSimplex I M (k + 1), s.integral σ.val.val =
      faceSum (A := (smoothSingularSubcomplex I M : SSet)) w s) :
    ∃ α : SmoothForm I M ℝ k, σ.val = mextDerivₗ I k α := by
  have h₀ : deRhamCohomology.integration I M (k + 1) (deRhamCohomology.mk I (k + 1) σ) = 0 :=
    (integration_mk_eq σ).trans (homologyπ_functionCocycle_eq_zero _ h)
  have h₁ := (bijective_integration (I := I) (M := M) (k + 1)).injective
    (h₀.trans (map_zero _).symm)
  have h₂ : σ.val ∈ LinearMap.range (mextDerivₗ I (M := M) (F := ℝ) k) := by
    rw [← exactForms_succ]
    exact (deRhamCohomology.mk_eq_zero_iff I (k + 1) σ).mp h₁
  obtain ⟨α, hα⟩ := h₂
  exact ⟨α, hα.symm⟩

end Manifold

end ComplexGeometry.Singular
