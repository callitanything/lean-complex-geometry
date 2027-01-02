module

import ComplexGeometry.Surface.Orientation.RegularIndex
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local degree at a finite regular fiber of a map between surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.Singular

open TauCeti Topology CategoryTheory AlgebraicTopology Module

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))

/-- Critical points away from the given fiber do not affect its degree. -/
theorem localDegree_of_finite_regular_fiber {y : Y} (hy : (f ⁻¹' {y}).Finite)
    (hf : ∀ x, f x = y → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : ∀ x, f x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    (complexFundamentalOrientation X (r := 1) hE).localDegree
      (complexFundamentalOrientation Y (r := 1) hF)
      (real_dimension_of_complex (r := 1) hE) f y = (f ⁻¹' {y}).ncard := by
  rw [HomologicalOrientation.localDegree_eq_sum_localIndex _ _
    (real_dimension_of_complex (r := 1) hE) (real_dimension_of_complex (r := 1) hF) f hy]
  have he : ∑ _x ∈ hy.toFinset, (1 : ℤ) = (f ⁻¹' {y}).ncard := by
    simp [Set.ncard_eq_toFinset_card _ hy]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro x hx
  have hxy : f x = y := hy.mem_toFinset.mp hx
  let U : Opens X := ⟨((f ⁻¹' {y}) \ {x})ᶜ,hy.sdiff.isClosed.isOpen_compl⟩
  have hxU : x ∈ U := fun h ↦ h.2 rfl
  exact localIndex_of_regular_on_open hE hF f hxU
    (fun z hz hz' ↦ by_contra fun hn ↦ hz ⟨hz'.trans hxy,hn⟩) (hf x hxy) (hd x hxy)

variable [CompactSpace X]

/-- Localization of the image of the fundamental class at a target point. -/
theorem localImage_complexFundamentalClass (y : Y) :
    singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) y 4
      ((complexFundamentalOrientation X (r := 1) hE).mapFundamentalClass
        (real_dimension_of_complex (r := 1) hE) f) =
    (complexFundamentalOrientation X (r := 1) hE).localDegree
      (complexFundamentalOrientation Y (r := 1) hF)
      (real_dimension_of_complex (r := 1) hE) f y •
      (complexFundamentalOrientation Y (r := 1) hF y).val := by
  let L := ModuleCat.of ℤ (ULift.{0} ℤ)
  let o := complexFundamentalOrientation X (r := 1) hE
  have h := congrArg (fun φ ↦ φ.hom (o.fundamentalClass (real_dimension_of_complex (r := 1) hE)))
    (homologyMap_comp_singularHomologyπ_ofSubset L f (T := {y}) (subset_refl _) 4)
  have hc : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage f.continuous).isCompact
  rw [HomologicalOrientation.mapFundamentalClass_def]
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ L y (k := 4) _).trans ?_
  refine h.trans ?_
  refine Eq.trans (congrArg (fun z ↦ localHomologyMap L f (T := {y}) (subset_refl _) 4 z)
    (o.singularHomologyπ_fundamentalClass (real_dimension_of_complex (r := 1) hE) hc)) ?_
  exact o.localHomologyMap_fundamentalClassOn_preimage_singleton
    (complexFundamentalOrientation Y (r := 1) hF) _ f hc

end ComplexGeometry.Singular
