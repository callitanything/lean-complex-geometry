module

import ComplexGeometry.Analysis.CriticalLocus.RegularEquation
import ComplexGeometry.Analysis.Coordinate.RegularZeroSet
import ComplexGeometry.Topology.Map.Compact.CountableImage
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Countably many critical values of an analytic scalar function

An uncountable image would persist in every neighborhood of a
nonempty part of the critical set. A regular equation puts such a part
in a hypersurface, reducing the dimension.
-/

public section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

universe u

private theorem countable_critical_image_induction (d : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V ≤ d → ∀ {f : V → ℂ} {S : Set V},
        AnalyticOnNhd ℂ f S → (∀ x ∈ S, fderiv ℂ f x = 0) → (f '' S).Countable := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hdim f S ha hc
    classical
    let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
    let : SecondCountableTopology V := e.toHomeomorph.secondCountableTopology
    by_contra hunc
    obtain ⟨T, hTS, ⟨x₀, hx₀⟩, huncT⟩ := exists_everywhere_uncountable_image hunc
    have hnon : ∀ x ∈ T, ¬ (f =ᶠ[𝓝 x] fun _ ↦ f x) := by
      intro x hx he
      have hlocal : {y | f y = f x} ∈ 𝓝 x := he
      apply huncT x hx _ hlocal
      apply (countable_singleton (f x)).mono
      rintro z ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    have haT : AnalyticOnNhd ℂ f T := fun x hx ↦ ha x (hTS hx)
    have hcT : ∀ x ∈ T, fderiv ℂ f x = 0 := fun x hx ↦ hc x (hTS hx)
    obtain ⟨g, hg, hzero, x, hxT, hreg⟩ :=
      exists_regular_equation_of_critical haT hcT ⟨x₀, hx₀, hnon x₀ hx₀⟩
    obtain ⟨P, i, O, N, hP, hO, hi, hN, _, hcover, _⟩ :=
      exists_parametrization_regular_zero (hg x hxT) (hzero x hxT) hreg
    let R : Set P := O ∩ i ⁻¹' T
    have haR : AnalyticOnNhd ℂ (f ∘ i) R := by
      intro y hy
      exact (haT (i y) hy.2).comp (hi y hy.1)
    have hcR : ∀ y ∈ R, fderiv ℂ (f ∘ i) y = 0 := by
      intro y hy
      rw [fderiv_comp y (haT (i y) hy.2).differentiableAt (hi y hy.1).differentiableAt,
        hcT (i y) hy.2, ContinuousLinearMap.zero_comp]
    have hcard : ((f ∘ i) '' R).Countable := ih (Module.finrank ℂ P)
      (lt_of_lt_of_le hP hdim) le_rfl haR hcR
    have hsubset : f '' (T ∩ N) ⊆ (f ∘ i) '' R := by
      rintro z ⟨y, ⟨hyT, hyN⟩, rfl⟩
      obtain ⟨v, hv, he⟩ := hcover ⟨hyN, hzero y hyT⟩
      exact ⟨v, ⟨hv, (show i v ∈ T from he.symm ▸ hyT)⟩, congrArg f he⟩
    exact huncT x hxT N hN (hcard.mono hsubset)

/-- It is enough to assume analyticity at the specified critical points. -/
theorem countable_image_of_fderiv_eq_zero {f : E → ℂ} {S : Set E}
    (ha : AnalyticOnNhd ℂ f S) (hc : ∀ x ∈ S, fderiv ℂ f x = 0) :
    (f '' S).Countable := by
  exact countable_critical_image_induction (Module.finrank ℂ E) le_rfl ha hc

end ComplexGeometry
