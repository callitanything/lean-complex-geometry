module

import ComplexGeometry.Curve.LinearSeries.PencilIsomorphism
import ComplexGeometry.Surface.Ruled.CompareSections
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.Ruled.FiberPoint
import ComplexGeometry.Surface.Ruled.SectionDivisor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A holomorphic ratio supplying a coordinate on every rational fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {σ τ ρ : B → M}
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hsσ : LeftInverse p σ)
  (hτ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ τ) (hsτ : LeftInverse p τ)
  (hρ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ ρ) (hsρ : LeftInverse p ρ)
variable [T2Space M] [PreconnectedSpace M]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
  (h₀ : ∀ b, σ b ≠ τ b) (h₁ : ∀ b, σ b ≠ ρ b) (h₂ : ∀ b, τ b ≠ ρ b)

include hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂

/-- Use two of the three sections for zero and infinity.
The third section trivializes the difference of their lines. -/
theorem exists_fiberPencil_of_three_sections (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    ∃ q : M → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      (∀ b, q (σ b) = ↑(0 : ℂ)) ∧ (∀ b, q (τ b) = RiemannSphere.infinity) ∧
      ∀ (b : B) (i : RiemannSphere → M), IsEmbeddedRationalCurve E i →
        range i = p ⁻¹' {b} → Bijective (q ∘ i) ∧
        ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (q ∘ i) x) := by
  obtain ⟨L,s,hs⟩ := exists_definingSection_of_section hp hσ hsσ e
  obtain ⟨K,t,ht⟩ := exists_definingSection_of_section hp hτ hsτ e
  obtain ⟨a⟩ := iso_of_rational_section_divisors hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf
    e hs ht h₁ h₂
  let u := a.sectionsEquiv s
  have hu (x : M) : u.val x = 0 ↔ x ∈ range σ := by
    rw [show u = a.sectionsEquiv s from rfl,Iso.sectionsEquiv_apply,mul_eq_zero,
      or_iff_right (a.ne_zero x),hs.zero_iff]
  have hz : commonZeros u t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨b,rfl⟩ := (hu x).mp hx.1
    obtain ⟨c,hc⟩ := (ht.zero_iff _).mp hx.2
    have hcb : c = b := (hsτ c).symm.trans ((congrArg p hc).trans (hsσ b))
    exact h₀ b (hc.symm.trans (congrArg τ hcb))
  refine ⟨pencilMap u t hz,contMDiff_pencilMap u t hz,?_,?_,?_⟩
  · intro b
    rw [pencilMap_eq_coe_iff,zero_mul,hu]
    exact mem_range_self b
  · exact fun b ↦ (pencilMap_eq_infinity_iff u t hz).mpr
      ((ht.zero_iff _).mpr (mem_range_self b))
  intro b i hi hi'
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  exact pencilMap_degree_one hz hi.holomorphic
    (ht.degree_pullback_fiber hp hτ hsτ d hi.holomorphic hi.embedding.injective hi.immersion hi')

end ComplexGeometry
