module

public import ComplexGeometry.Surface.Elliptic.Betti.SphereTubeBetti
public import ComplexGeometry.Surface.Elliptic.Betti.FiberComplement
public import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Curve.Topology.CurveBetti
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Combinatorics.SimpleGraph.Init
public import ANNS.ChapterII.FlatChernNatural
public import ComplexGeometry.Algebra.AbelianGroup.IntegerDualQuotient
public import ComplexGeometry.Algebra.Character.IntegralMultiple
public import ComplexGeometry.Analysis.Cauchy.ParameterPrimitive
public import ComplexGeometry.Analysis.Gluing.Normal.TangentSplitting
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
public import ComplexGeometry.LineBundle.Euler.TensorAdditivity
public import ComplexGeometry.Manifold.Covering.Basic
public import ComplexGeometry.Manifold.Topology.RealEmbedding
public import ComplexGeometry.Manifold.Topology.SmoothRetraction
public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
public import ComplexGeometry.Sheaf.Open.Restriction.OpenCohomologyGerm
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberSecondQuotient
public import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageCriterion
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
public import ComplexGeometry.Surface.Intersection.Euler.LocalProduct
public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTraceSum
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.RingTheory.Finiteness.Quotient
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Complex.EulerClass
public import TauCeti.Geometry.Manifold.Instances.Quotient

/-!
# First Betti number one when the base is the sphere and the Euler characteristic vanishes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

/-- Compare the complement count by meridians with that by invariant
periods. Include one extra point so that the base open is punctured
even in the absence of multiple fibers. -/
theorem firstBettiNumber_of_sphere_euler_zero (hm : IsRelativelyMinimal E p) :
    firstBettiNumber X = 1 := by
  let c := Classical.choice f.nonempty
  let S := insert c (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)})
  have hs : S.Finite := f.finite_criticalValues.insert c
  have hn : S.Nonempty := ⟨c,Set.mem_insert c _⟩
  have hd (x : X) (h : p x ∉ S) : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    by_contra fun hx ↦ h (Set.mem_insert_of_mem c ⟨x,hx,rfl⟩)
  have hb := (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  have h₁ := f.firstBettiNumber_delete_fibers hb ha hχ hm hs
  have hF : firstBettiNumber X = (Module.finrank ℚ (RationalCohomology X 1) : ℕ∞) :=
    bettiNumber_eq_finrank_rationalCohomology_compact E X 1
  have hfin : firstBettiNumber ↥(p ⁻¹' Sᶜ) ≠ ⊤ := by
    rw [h₁,hF]
    simp
  have h₂ := f.firstBettiNumber_punctured_sphere_tube ha hχ hs hn hd hfin
  rw [h₁,hF,← ENat.natCast_add] at h₂
  have h : Module.finrank ℚ (RationalCohomology X 1) + Nat.card S =
      Nat.card S - 1 + 2 := by exact_mod_cast h₂
  let : Finite S := hs.to_subtype
  have : Nonempty S := hn.to_subtype
  have := Nat.card_pos (α := S)
  rw [hF,show Module.finrank ℚ (RationalCohomology X 1) = 1 by omega,Nat.cast_one]

end ComplexGeometry.IsEllipticFibration
