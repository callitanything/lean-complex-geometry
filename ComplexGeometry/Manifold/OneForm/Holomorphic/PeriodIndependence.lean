module

import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodDifferential
import ComplexGeometry.Sheaf.Period.Rational.FullPeriodLifts
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.OneForm.Holomorphic.LatticePrimitive

/-!
# Independence of the differentials of full period coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J : Type} [Fintype J] {U : X → Opens X} {g : X → X → J → ℂ}

theorem linearIndependent_of_period_lifts {α : J → holomorphicOneForms E X}
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (ha : ∀ i j x, x ∈ U i → (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x)
    (hs : ∀ f : (J → ℂ) →ₗ[ℝ] ℝ, (∀ i x, x ∈ U i →
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f (g i y) : ℂ)) x) → f = 0) :
    LinearIndependent ℂ α := by
  classical
  refine (Fintype.linearIndependent_iff (R := ℂ) (v := α)).mpr ?_
  intro c hc j
  let l : (J → ℂ) →ₗ[ℂ] ℂ := ∑ k, c k • LinearMap.proj k
  let f := Complex.reLm.comp (l.restrictScalars ℝ)
  have he (z : J → ℂ) : f z = (∑ k, c k * z k).re := by
    simp [f,l]
  have hf : f = 0 := by
    apply hs
    intro i x hi
    apply (contMDiffAt_const (c := (f (g i x) : ℂ))).congr_of_eventuallyEq
    filter_upwards [locallyConstant_of_period_relation hg ha c hc hi] with y hy
    simp only [he, hy]
  by_contra hj
  have ht := he (Pi.single j (c j)⁻¹)
  simp [hf, Pi.single_apply, hj] at ht

theorem exists_independent_period_lifts [FiniteDimensional ℂ E] [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] {q : ℕ}
    (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (b : Basis (Fin (2 * q)) ℝ (Fin q → ℂ)) (U : X → Opens X)
        (g : X → X → Fin q → ℂ) (α : Fin q → holomorphicOneForms E X), (∀ i, i ∈ U i) ∧
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      (∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (range b)) ∧
      (∀ i j x, x ∈ U i → (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x) ∧
      LinearIndependent ℂ α := by
  obtain ⟨b,U,g,hU,hg,hl,hs⟩ := exists_full_period_lifts hq hb
  obtain ⟨α,ha⟩ := exists_differential_of_lattice_lifts hU hg hl
  exact ⟨b,U,g,α,hU,hg,hl,ha,linearIndependent_of_period_lifts hg ha hs⟩

end ComplexGeometry
