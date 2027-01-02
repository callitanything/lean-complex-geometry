module

public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexPeriods
import ComplexGeometry.Topology.Homology.Singular.RealNaturality
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing

/-!
# Periods and pullback by smooth maps

The period of a pullback is the period of the image class in integral
homology. This holds for real and complex values in every degree.
-/

@[expose] public noncomputable section

open Function IsManifold CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Singular TauCeti

section Forms

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  {f : N → M} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) (k : ℕ)

/-- Pullback commutes with a constant linear map of the values. -/
theorem mapCoeff_pullback {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (φ : SmoothForm 𝓘(ℝ,E) M V k) :
    SmoothForm.mapCoeff L (SmoothForm.mpullback f hf φ) =
      SmoothForm.mpullback f hf (SmoothForm.mapCoeff L φ) := by
  apply Subtype.ext
  funext x
  ext v
  simp

/-- Pullback of closed forms with complex values. -/
def complexClosedPullback : complexClosedForms E M k →ₗ[ℂ] complexClosedForms F N k where
  toFun φ := ⟨SmoothForm.mpullback f hf φ.val,by
    have h : mextDerivₗ 𝓘(ℝ,E) k φ.val = 0 := φ.property
    change mextDerivₗ 𝓘(ℝ,F) k _ = 0
    rw [SmoothForm.mextDerivₗ_mpullback,h,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' z φ := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    simp

theorem pullback_mem_complexExact {φ : SmoothForm 𝓘(ℝ,E) M ℂ k}
    (h : φ ∈ complexExactForms E M k) :
    SmoothForm.mpullback f hf φ ∈ complexExactForms F N k := by
  cases k with
  | zero =>
    have h0 : φ = 0 := h
    rw [h0,map_zero]
    exact zero_mem _
  | succ k =>
    obtain ⟨ψ,rfl⟩ := h
    exact ⟨SmoothForm.mpullback f hf ψ,SmoothForm.mextDerivₗ_mpullback f hf k ψ⟩

/-- Pullback of complex de Rham classes by a smooth map. -/
def complexDeRhamPullback : ComplexDeRham E M k →ₗ[ℂ] ComplexDeRham F N k :=
  Submodule.mapQ _ _ (complexClosedPullback hf k) fun _ h ↦ pullback_mem_complexExact hf k h

theorem complexDeRhamPullback_mk (φ : complexClosedForms E M k) :
    complexDeRhamPullback hf k (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (complexClosedPullback hf k φ) := rfl

/-- Pullback commutes with taking real and imaginary parts. -/
theorem complexDeRhamParts_pullback (a : ComplexDeRham E M k) :
    complexDeRhamParts F N k (complexDeRhamPullback hf k a) =
      (deRhamCohomology.map f hf k (complexDeRhamParts E M k a).1,
        deRhamCohomology.map f hf k (complexDeRhamParts E M k a).2) := by
  obtain ⟨φ,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [complexDeRhamPullback_mk,complexDeRhamParts_mk,complexDeRhamParts_mk]
  dsimp only
  rw [deRhamCohomology.map_mk,deRhamCohomology.map_mk]
  have h (L : ℂ →L[ℝ] ℝ) : complexClosedCoeff L (complexClosedPullback hf k φ) =
      closedForms.mpullback f hf k (complexClosedCoeff L φ) :=
    Subtype.ext ((mapCoeff_pullback hf k L φ.val).trans
      (closedForms.coe_mpullback f hf k (complexClosedCoeff L φ)).symm)
  rw [h,h]

end Forms

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {f : N → M} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) (k : ℕ)

/-- The period of a pullback is the period of the image class. -/
theorem deRhamPeriodEquiv_pullback (a : deRhamCohomology 𝓘(ℝ,E) M k) (c : IntegralHomology N k) :
    deRhamPeriodEquiv F N k (deRhamCohomology.map f hf k a) c =
      deRhamPeriodEquiv E M k a (IntegralHomology.map ⟨f,hf.continuous⟩ k c) := by
  rw [deRhamPeriodEquiv_apply,deRhamPeriodEquiv_apply,deRhamHom_map,realHomologyMap_natural]
  exact ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality
    (TopCat.ofHom ⟨f,hf.continuous⟩) ℝ k (deRhamHom 𝓘(ℝ,E) M k a)) (realHomologyMap N k c)

/-- The same formula for complex values. -/
theorem complexDeRhamPeriodEquiv_pullback (a : ComplexDeRham E M k) (c : IntegralHomology N k) :
    complexDeRhamPeriodEquiv F N k (complexDeRhamPullback hf k a) c =
      complexDeRhamPeriodEquiv E M k a (IntegralHomology.map ⟨f,hf.continuous⟩ k c) := by
  rw [complexDeRhamPeriodEquiv_apply,complexDeRhamPeriodEquiv_apply,complexDeRhamParts_pullback,
    deRhamPeriodEquiv_pullback,deRhamPeriodEquiv_pullback]

end ComplexGeometry
