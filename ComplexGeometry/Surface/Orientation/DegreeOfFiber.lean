module

import ComplexGeometry.Surface.Orientation.FiniteFiberDegree
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An integral pushforward formula from one finite regular fiber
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
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y]

/-- The image of the fundamental class is determined by a single regular
fiber, possibly empty, on a connected target. -/
theorem mapFundamentalClass_of_finite_regular_fiber {y : Y} (hy : (f ⁻¹' {y}).Finite)
    (hf : ∀ x, f x = y → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : ∀ x, f x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    (complexFundamentalOrientation X (r := 1) hE).mapFundamentalClass
      (real_dimension_of_complex (r := 1) hE) f =
    ((f ⁻¹' {y}).ncard : ℤ) • (complexFundamentalOrientation Y (r := 1) hF).fundamentalClass
      (real_dimension_of_complex (r := 1) hF) := by
  let := ChartedSpace.locallyPathConnectedSpace F Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  have hD : ∀ z : Y, ∃ w ∈ ({y} : Set Y), Joined w z :=
    fun z ↦ ⟨y,rfl,PathConnectedSpace.joined _ _⟩
  apply singularHomology_ext_of_singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
    (real_dimension_of_complex (r := 1) hF) hD
  intro z hz
  rw [show z = y from hz]
  refine (localImage_complexFundamentalClass hE hF f y).trans ?_
  rw [localDegree_of_finite_regular_fiber hE hF f hy hf hd,
    map_zsmul, HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]

include hE hF in
omit [CompactSpace Y] in
theorem ncard_eq_of_finite_regular_fibers {y : Y} (hy : (f ⁻¹' {y}).Finite)
    (hf : ∀ x, f x = y → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : ∀ x, f x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x))
    {z : Y} (hz : (f ⁻¹' {z}).Finite)
    (hf' : ∀ x, f x = z → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd' : ∀ x, f x = z → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    (f ⁻¹' {y}).ncard = (f ⁻¹' {z}).ncard := by
  have hp : IsProperMap f := f.continuous.isProperMap
  have h := localDegree_of_finite_regular_fiber hE hF f hy hf hd
  have h' := localDegree_of_finite_regular_fiber hE hF f hz hf' hd'
  rw [HomologicalOrientation.localDegree_eq_degree _ _ _
    (real_dimension_of_complex (r := 1) hF) hp] at h h'
  exact Int.ofNat_inj.mp (h.symm.trans h')

end ComplexGeometry.Singular
