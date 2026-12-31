module

public import ComplexGeometry.Curve.Normalization.Defect.FiberQuotient

/-!
# Independent values and the number of branches of a finite map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open Module

namespace holomorphicGerms

variable (a : ↥(i ⁻¹' {x}))

/-- Differences of values on the fiber, relative to one point of it. -/
def relativeValues : fiberQuotient hi x →ₗ[ℂ] (↥(i ⁻¹' {x}) → ℂ) := by
  let f : (∀ c : ↥(i ⁻¹' {x}), ↥(holomorphicGerms F c.val)) →ₗ[ℂ] (↥(i ⁻¹' {x}) → ℂ) :=
    LinearMap.pi fun c ↦
      (value.toLinearMap.comp (LinearMap.proj c)) - (value.toLinearMap.comp (LinearMap.proj a))
  refine (LinearMap.range (fiberPullback hi x).toLinearMap).liftQ f ?_
  rintro _ ⟨u,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext c
  exact sub_eq_zero.mpr ((value_fiberPullback hi u c).trans (value_fiberPullback hi u a).symm)

theorem relativeValues_mk (u : ∀ c : ↥(i ⁻¹' {x}), ↥(holomorphicGerms F c.val))
    (c : ↥(i ⁻¹' {x})) :
    relativeValues hi a (Submodule.Quotient.mk u) c = value (u c) - value (u a) := rfl

/-- Supply the common additive constant as an independent variable. -/
def branchValues : fiberQuotient hi x × ℂ →ₗ[ℂ] (↥(i ⁻¹' {x}) → ℂ) :=
  (relativeValues hi a).coprod (LinearMap.pi fun _ ↦ LinearMap.id)

theorem branchValues_mk (u : ∀ c : ↥(i ⁻¹' {x}), ↥(holomorphicGerms F c.val))
    (z : ℂ) (c : ↥(i ⁻¹' {x})) :
    branchValues hi a (Submodule.Quotient.mk u, z) c = value (u c) - value (u a) + z := rfl

theorem surjective_branchValues : Surjective (branchValues hi a) := by
  intro w
  let u := fun c : ↥(i ⁻¹' {x}) ↦ algebraMap ℂ (holomorphicGerms F c.val) (w c)
  refine ⟨(Submodule.Quotient.mk u, w a),?_⟩
  funext c
  rw [branchValues_mk]
  simp only [u,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_add_cancel]

theorem card_le_finrank_fiberQuotient_add_one (hf : (i ⁻¹' {x}).Finite)
    [FiniteDimensional ℂ (fiberQuotient hi x)] :
    Nat.card ↥(i ⁻¹' {x}) ≤ finrank ℂ (fiberQuotient hi x) + 1 := by
  let := hf.fintype
  cases isEmpty_or_nonempty ↥(i ⁻¹' {x}) with
  | inl h => simp
  | inr h =>
    obtain ⟨c⟩ := h
    have he := LinearMap.finrank_le_finrank_of_surjective (surjective_branchValues hi c)
    rwa [finrank_pi,finrank_prod,finrank_self,← Nat.card_eq_fintype_card] at he

end holomorphicGerms

end ComplexGeometry
