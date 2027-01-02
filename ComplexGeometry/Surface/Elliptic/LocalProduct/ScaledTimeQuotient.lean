module

import ComplexGeometry.Manifold.Flow.Period.ScaledTimeChart
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Manifold.Product.ProductCharts

/-!
# The scaled projection to a fixed translation quotient
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B C D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace D B] [TopologicalSpace C] [ChartedSpace D C]
  {p : X → B} {P : ℂ × B → X} {q : B → C} {U : Set B} {a : B → ℂ}
  (L : Submodule ℤ ℂ) [DiscreteTopology L]
  (hq : IsLocalDiffeomorph 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ q) (hi : Injective q)
  (ho : IsOpen U) (ha : ∀ b ∈ U, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ a b ∧ a b ≠ 0)

include hq ho ha in
theorem isLocalDiffeomorphAt_timeQuotient (x : ℂ × B) (hx : x.2 ∈ U) :
    IsLocalDiffeomorphAt (𝓘(ℂ).prod 𝓘(ℂ,D)) (𝓘(ℂ,D).prod 𝓘(ℂ)) ∞
      (fun y : ℂ × B ↦ (q y.2,translationProjection L ((a y.2)⁻¹ * y.1))) x :=
  (isLocalDiffeomorphAt_scaledTime ho ha x hx).comp _ _
    ((isLocalDiffeomorph_prod hq (isLocalDiffeomorph_translationProjection L)) _)

include ha in
omit [TopologicalSpace C] [ChartedSpace D C] [DiscreteTopology L] in
theorem image_timeQuotient :
    (fun y : ℂ × B ↦ (q y.2,translationProjection L ((a y.2)⁻¹ * y.1))) '' (univ ×ˢ U) =
      (q '' U) ×ˢ univ := by
  ext ⟨c,w⟩
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y.2,hy.2,congrArg Prod.fst he⟩,mem_univ _⟩
  · rintro ⟨⟨b,hb,rfl⟩,-⟩
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective w
    refine ⟨(a b * t,b),⟨mem_univ _,hb⟩,Prod.ext rfl ?_⟩
    exact congrArg (translationProjection L) (inv_mul_cancel_left₀ (ha b hb).2 t)

end ComplexGeometry
