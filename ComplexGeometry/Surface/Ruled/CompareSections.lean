module

import ComplexGeometry.Surface.Ruled.FiberPoint
import ComplexGeometry.Surface.Ruled.FiberLine
import ComplexGeometry.LineBundle.Section.Triviality
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Two sections of a rational fibration compared along a third
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
variable {σ τ ρ : B → M}
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hsσ : LeftInverse p σ)
  (hτ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ τ) (hsτ : LeftInverse p τ)
  (hρ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ ρ) (hsρ : LeftInverse p ρ)

include hsσ hsρ in
omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] [FiniteDimensional ℂ E] in
theorem IsDefiningSection.isTrivial_pullback_of_disjoint_section {s : L.sections}
    (hs : IsDefiningSection s (range σ)) (h : ∀ b, σ b ≠ ρ b) :
    (L.pullback hρ).IsTrivial := by
  refine ⟨L.pullbackSections hρ s,fun b hz ↦ ?_⟩
  obtain ⟨a,ha⟩ := (hs.zero_iff (ρ b)).mp hz
  have hab : a = b := (hsσ a).symm.trans ((congrArg p ha).trans (hsρ b))
  exact h b ((congrArg σ hab).symm.trans ha)

variable [T2Space M] [PreconnectedSpace M]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})

include hp hpr hd hf hσ hsσ hτ hsτ hρ hsρ in
/-- Two horizontal section divisors define isomorphic lines over the
original base if a third section is disjoint from both. -/
theorem iso_of_rational_section_divisors (e : E ≃ₗ[ℂ] ℂ × ℂ) {s : L.sections} {t : K.sections}
    (hs : IsDefiningSection s (range σ)) (ht : IsDefiningSection t (range τ))
    (h₁ : ∀ b, σ b ≠ ρ b) (h₂ : ∀ b, τ b ≠ ρ b) :
    Nonempty (L.Iso K) := by
  have hc (b : B) : IsConnected (p ⁻¹' {b}) := by
    obtain ⟨i,hi,hi'⟩ := hf b
    rw [← hi']
    exact isConnected_range hi.holomorphic.continuous
  apply isTrivial_homLine_iff.mp
  apply isTrivial_of_section_and_fibers e hp hpr hd hc hρ (funext hsρ)
  · intro b
    obtain ⟨i,hi,hi'⟩ := hf b
    have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
    apply isTrivialOnRegularFiber_homLine_of_degree_eq hp e _ hi hi'
    have h := hi.embedding.injective
    rw [hs.degree_pullback_fiber hp hσ hsσ d hi.holomorphic h hi.immersion hi',
      ht.degree_pullback_fiber hp hτ hsτ d hi.holomorphic h hi.immersion hi']
  have hv := hs.isTrivial_pullback_of_disjoint_section hsσ hρ hsρ h₁
  have hw := ht.isTrivial_pullback_of_disjoint_section hsτ hρ hsρ h₂
  rw [homLine,pullback_tensor,pullback_power]
  apply isTrivial_homLine_iff.mpr
  obtain ⟨v⟩ := (isTrivial_iff_iso _).mp hv
  obtain ⟨w⟩ := (isTrivial_iff_iso _).mp hw
  exact ⟨v.symm.trans w⟩

end ComplexGeometry.LineCocycle
