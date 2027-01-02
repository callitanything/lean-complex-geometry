module

public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField
import ComplexGeometry.Manifold.VectorField.VelocityDifferential
import ComplexGeometry.Manifold.VectorField.GluingVelocity

/-!
# Tangency and transition of the normalized field, including at multiple fibers
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable {i j : κ} {x : X}

theorem modelDifferential_verticalField (hi : p x ∈ R.domain i) :
    modelDifferential E ℂ p x (verticalField hp hs R U hU e i x) = 0 := by
  let V := verticalField hp hs R U hU e i
  have he : ∀ᶠ y in 𝓝 x, p y ∈ R.domain i :=
    hp.continuous.continuousAt.eventually ((R.domain i).isOpen.eventually_mem hi)
  have hd := ((holomorphic_verticalField hp hs R U hU e hi).differential
    hp.contMDiffAt).continuousAt
  have ht : tangentCoordChange 𝓘(ℂ) (p x) (p x) (p x)
      (modelDifferential E ℂ p x (V x)) = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq hd.tendsto tendsto_const_nhds
    apply ((mem_closure_iff_frequently.mp
      (dense_nonzero_vertical_form hp hs R U hU x)).and_eventually he).mono
    rintro y ⟨hu,hy⟩
    rw [verticalField_eq hp hs R U hU e hy hu,modelDifferential_verticalVector,map_zero]
  rw [tangentCoordChange_self (by simp)] at ht
  exact ht

/-- Changing the base frame scales the velocity by the inverse of
the coefficient transition, hence time by the transition itself. -/
theorem verticalField_change (hi : p x ∈ R.domain i) (hj : p x ∈ R.domain j) :
    verticalField hp hs R U hU e j x =
      (R.factor i j (p x))⁻¹ • verticalField hp hs R U hU e i x := by
  have hn := ((R.domain i).isOpen.inter (R.domain j).isOpen).mem_nhds
    (show p x ∈ _ from ⟨hi,hj⟩)
  have hf := ((R.regular i j (p x) ⟨hi,hj⟩).contMDiffAt hn).inv₀ (R.factor_ne_zero hi hj)
  apply IsHolomorphicVectorFieldAt.eq_of_dense (dense_nonzero_vertical_form hp hs R U hU)
    (holomorphic_verticalField hp hs R U hU e hj)
    ((holomorphic_verticalField hp hs R U hU e hi).smul (hf.comp x hp.contMDiffAt))
  filter_upwards [hp.continuous.continuousAt (x := x) |>.eventually hn] with y hy
  intro hu
  rw [verticalField_eq hp hs R U hU e (show p y ∈ R.domain j from hy.2) hu,
    verticalField_eq hp hs R U hU e (show p y ∈ R.domain i from hy.1) hu]
  exact verticalVector_change hp R U e hy.1 hy.2

end ComplexGeometry
