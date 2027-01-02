module

public import ComplexGeometryHRR.LineConvention
public import ComplexGeometryHRR.LinePresentation
public import ComplexGeometryHRR.ThreefoldRiemannRoch
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.CohomologyRationalization
public import AtiyahSinger.Topology.EvenCohomologyRing
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Model

public section

/-!
# Riemann–Roch for line bundles on complex threefolds

For a holomorphic line bundle `L` with `ℓ = c₁(L)` and `t_i = c_i(T_X)`, the formula is

`24 χ(L) = ∫ 4ℓ³ + 6t₁ℓ² + 2(t₁² + t₂)ℓ + t₁t₂`.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory TopologicalSpace
open ComplexGeometry ComplexGeometry.ANNSComparison
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {ι : Type*} (L : LineCocycle E X ι)

/-- The rational first Chern class of a line cocycle, in the ring of even cohomology. It is
defined by the class `indexChern` of the index library. On a connected manifold it is the image
of `LineCocycle.firstChern`, by `lineChern_eq_firstChernLift`. -/
@[expose] def lineChern : SingularEvenCohomology ℚ X :=
  singularEvenCohomologyOf ℚ X 1 (singularCohomologyRationalization X 2 (indexChern L))

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- On a connected manifold the class is that of the exponential sequence. Connectedness is
inherited from `index_chern_lift`. The comparison on each component is not carried out here. -/
theorem lineChern_eq_firstChernLift [ConnectedSpace X] :
    lineChern E X L = singularEvenCohomologyOf ℚ X 1
      (singularCohomologyRationalization X 2 L.firstChernLift) := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rw [lineChern, index_chern_lift]

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- The class of a topologically trivial line bundle on a connected manifold vanishes. -/
theorem lineChern_eq_zero [ConnectedSpace X] (hL : L.IsContinuouslyTrivial) :
    lineChern E X L = 0 := by
  rw [lineChern_eq_firstChernLift, L.firstChernLift_eq_zero_iff.mpr hL]
  exact (congrArg (singularEvenCohomologyOf ℚ X 1)
    (map_zero (singularCohomologyRationalization X 2).hom)).trans (map_zero _)


end IndexInterop
