module

public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# De Rham classes of top degree and integrals

On a compact connected oriented manifold a class of top degree is determined by its integral.
-/

public noncomputable section

namespace ComplexGeometry
open TauCeti
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {n : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin n))

/-- A closed form of top degree with integral zero is exact. -/
theorem topClass_eq_zero_of_integral_eq_zero (σ : closedForms 𝓘(ℝ, E) M n)
    (h : integralTopForm o σ.val.val = 0) : deRhamCohomology.mk 𝓘(ℝ, E) n σ = 0 := by
  let τ : compactlySupportedClosedForms 𝓘(ℝ, E) M n :=
    ⟨σ.val, (mem_compactlySupportedClosedForms _).mpr
      ⟨(mem_compactlySupportedForms _).mpr (isClosed_tsupport _).isCompact, σ.property⟩⟩
  have hz : compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E) n τ = 0 := by
    apply compactlySupportedDeRhamCohomology.injective_integral o
    rw [compactlySupportedDeRhamCohomology.integral_mk, map_zero]
    exact h
  have h' := compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk 𝓘(ℝ, E) n τ
  rw [hz, map_zero] at h'
  exact h'.symm

private theorem eq_smul_of_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (S : Submodule ℝ V) (J : V →ₗ[ℝ] ℝ) (q : S →ₗ[ℝ] W)
    (hk : ∀ v : S, J v = 0 → q v = 0) {τ : S} (h : J τ = 1) (σ : S) : q σ = J σ • q τ := by
  have hz := hk (σ - J σ • τ) (by
    rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, h, smul_eq_mul, mul_one,
      sub_self])
  rwa [map_sub, map_smul, sub_eq_zero] at hz

/-- The class of a closed form of top degree is determined by its integral. -/
theorem topClass_eq_integral_smul {σ τ : closedForms 𝓘(ℝ, E) M n}
    (h : integralTopForm o τ.val.val = 1) :
    deRhamCohomology.mk 𝓘(ℝ, E) n σ =
      integralTopForm o σ.val.val • deRhamCohomology.mk 𝓘(ℝ, E) n τ := by
  have hJ (η : SmoothForm 𝓘(ℝ, E) M ℝ n) := SmoothForm.integralTopFormₗ_apply o η
  refine (eq_smul_of_ker (closedForms 𝓘(ℝ, E) M n) (SmoothForm.integralTopFormₗ o)
    (deRhamCohomology.mk 𝓘(ℝ, E) n)
    (fun η hη ↦ topClass_eq_zero_of_integral_eq_zero o η ((hJ η.val).symm.trans hη))
    ((hJ τ.val).trans h) σ).trans ?_
  rw [hJ σ.val]

end ComplexGeometry
