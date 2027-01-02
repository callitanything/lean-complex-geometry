module

import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Fiber

/-!
# The type decomposition of forms on a complex manifold

A complex-valued form on a complex manifold is the sum of its components of type `(p, q)`. The
proof uses the basis of the exterior algebra of the letters. The vendored selection of TauCeti
contains the definition of the type projections but not this decomposition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.FiberHodge
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

variable (E) in
/-- The complex structure of the tangent space at a point, on the model space. -/
abbrev structureAt (x : M) : E →L[ℝ] E := (J₀).toEndomorphism x

/-- Induction over the types of a form on a tangent space. -/
theorem induction_isOfType (x : M) {P : (E [⋀^Fin k]→L[ℝ] ℂ) → Prop} (zero : P 0)
    (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ))
    (typed : ∀ p q (φ : E [⋀^Fin k]→L[ℝ] ℂ), φ.IsOfType (structureAt E x) p q → P φ)
    (φ : E [⋀^Fin k]→L[ℝ] ℂ) : P φ := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let R (w : Alg (Module.finrank ℂ E)) : E [⋀^Fin k]→L[ℝ] ℂ :=
    (realize k w).compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ)
  have hR (w w') : R (w + w') = R w + R w' := by
    simp only [R, map_add]
    rfl
  have hR₀ : R 0 = 0 := by
    simp only [R, map_zero]
    rfl
  let g : Alt (Module.finrank ℂ E) k :=
    φ.compContinuousLinearMap (e.symm.toContinuousLinearMap.restrictScalars ℝ)
  have hφ : φ = R (encode g) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    change φ v = realize k (encode g) (e ∘ v)
    rw [realize_encode]
    exact congrArg φ (funext fun i ↦ (e.symm_apply_apply (v i)).symm)
  obtain ⟨c, hc⟩ := exists_sum_blade (encode_mem g)
  rw [hφ, hc]
  have hs (S : Finset (Set.powersetCard (Fin (Module.finrank ℂ E + Module.finrank ℂ E)) k)) :
      P (R (∑ s ∈ S, c s • blade s.val)) := by
    classical
    induction S using Finset.induction_on with
    | empty => rwa [Finset.sum_empty, hR₀]
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, hR]
      obtain ⟨a, b, hab, ht, -⟩ := exists_type_blade s
      exact add _ _ (typed a b _ (isOfType_comp e hab (w := c s • blade s.val)
        (by change _ ∈ _; rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ (c s) ht) x)) ih
  exact hs Finset.univ

theorem sum_typeProjection_apply (x : M) (φ : E [⋀^Fin k]→L[ℝ] ℂ) :
    ∑ pq ∈ Finset.antidiagonal k,
      (structureAt E x).typeProjection pq.1 pq.2 φ = φ := by
  refine induction_isOfType x (P := fun φ ↦ ∑ pq ∈ Finset.antidiagonal k,
      (structureAt E x).typeProjection pq.1 pq.2 φ = φ) ?_ (fun φ ψ h h' ↦ ?_)
    (fun p q φ h ↦ ?_) φ
  · exact Finset.sum_eq_zero fun _ _ ↦ map_zero _
  · refine (Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _).trans ?_
    exact Finset.sum_add_distrib.trans (congrArg₂ (· + ·) h h')
  · refine (Finset.sum_eq_single (p, q) (fun pq _ hne ↦ h.typeProjection_of_ne hne)
      fun hn ↦ ?_).trans h.typeProjection_self
    exact absurd (Finset.mem_antidiagonal.mpr (ContinuousAlternatingMap.isOfType_iff.mp h).1) hn

theorem isOfType_typeProjection_apply (x : M) {p q : ℕ} (hpq : p + q = k)
    (φ : E [⋀^Fin k]→L[ℝ] ℂ) : ((structureAt E x).typeProjection p q φ :
      E [⋀^Fin k]→L[ℝ] ℂ).IsOfType (structureAt E x) p q := by
  have hz : (0 : E [⋀^Fin k]→L[ℝ] ℂ).IsOfType (structureAt E x) p q :=
    ContinuousAlternatingMap.isOfType_iff.mpr ⟨hpq, (map_zero _).trans
      (ContinuousAlternatingMap.ext fun _ ↦ (mul_zero (((p : ℂ) - q) * Complex.I)).symm)⟩
  refine induction_isOfType x (P := fun φ ↦ ((structureAt E x).typeProjection p q φ :
    E [⋀^Fin k]→L[ℝ] ℂ).IsOfType (structureAt E x) p q) ?_ (fun φ ψ h h' ↦ ?_)
      (fun a b φ h ↦ ?_) φ
  · exact (map_zero ((structureAt E x).typeProjection p q :
      Module.End ℂ (E [⋀^Fin k]→L[ℝ] ℂ))).symm ▸ hz
  · refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨hpq, ?_⟩
    have h₁ := (ContinuousAlternatingMap.isOfType_iff.mp h).2
    have h₂ := (ContinuousAlternatingMap.isOfType_iff.mp h').2
    rw [map_add, map_add, h₁, h₂]
    exact ContinuousAlternatingMap.ext fun _ ↦ (mul_add _ _ _).symm
  · by_cases hab : (p, q) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact h.typeProjection_self.symm ▸ h
    · exact (h.typeProjection_of_ne hab).symm ▸ hz

/-- **The type decomposition.** A form on a complex manifold is the sum of its components. -/
theorem sum_typeProjection (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    ∑ pq ∈ Finset.antidiagonal k, (J₀).typeProjection pq.1 pq.2 φ = φ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  refine Eq.trans ?_ (sum_typeProjection_apply (E := E) x (φ.val x : E [⋀^Fin k]→L[ℝ] ℂ))
  let ev : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →+ (E [⋀^Fin k]→L[ℝ] ℂ) :=
    { toFun := fun φ ↦ φ.val x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun pq _ ↦ ?_)
  exact congrFun (TauCeti.SmoothAlmostComplexStructure.coe_typeProjection _ _ _ φ) x

/-- The components of a form have the types which index them. -/
theorem isOfType_typeProjection {p q : ℕ} (hpq : p + q = k)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : ((J₀).typeProjection p q φ).IsOfType J₀ p q := by
  refine TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨hpq, fun x ↦ ?_⟩
  rw [TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact isOfType_typeProjection_apply (E := E) x hpq (φ.val x : E [⋀^Fin k]→L[ℝ] ℂ)

end ComplexGeometry.FormComparison
