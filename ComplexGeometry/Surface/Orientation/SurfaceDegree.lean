module

import ComplexGeometry.Manifold.Topology.RegularOrientation
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Degree one from regular singleton fibers on each component
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory AlgebraicTopology Module Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold

universe u v w

namespace ComplexGeometry.Singular

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))
  [CompactSpace X] [CompactSpace Y]

/-- One regular singleton fiber on each component suffices. -/
theorem mapFundamentalClass_of_regular (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)
    (h : ∀ y, ∃ x, Joined (f x) y ∧ f ⁻¹' {f x} ⊆ {x} ∧
      Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    (complexFundamentalOrientation X (r := 1) hE).mapFundamentalClass
      (real_dimension_of_complex (r := 1) hE) f =
    (complexFundamentalOrientation Y (r := 1) hF).fundamentalClass
      (real_dimension_of_complex (r := 1) hF) := by
  let D := {y | ∃ x, f x = y ∧ f ⁻¹' {f x} ⊆ {x} ∧
    Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}
  have hD : ∀ y, ∃ z ∈ D, Joined z y := by
    intro y
    obtain ⟨x,hxy,hx⟩ := h y
    exact ⟨f x, ⟨x,rfl,hx⟩,hxy⟩
  apply singularHomology_ext_of_singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
    (real_dimension_of_complex (r := 1) hF) hD
  rintro _ ⟨x,rfl,hx,hd⟩
  let o := complexFundamentalOrientation X (r := 1) hE
  let p := complexFundamentalOrientation Y (r := 1) hF
  have h₁ := o.singularHomologyToLocalHomology_fundamentalClass
    (real_dimension_of_complex (r := 1) hE) x
  have h₂ := p.singularHomologyToLocalHomology_fundamentalClass
    (real_dimension_of_complex (r := 1) hF) (f x)
  have hm := singularHomologyToLocalHomology_singularHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
    f hx (o.fundamentalClass (real_dimension_of_complex (r := 1) hE))
  rw [h₁,map_complexOrientation_of_regular hE hF f hx (hf x) hd] at hm
  rw [HomologicalOrientation.mapFundamentalClass_def]
  exact hm.trans h₂.symm

end ComplexGeometry.Singular
