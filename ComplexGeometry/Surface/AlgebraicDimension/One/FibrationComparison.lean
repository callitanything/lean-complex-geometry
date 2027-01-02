module

public import ComplexGeometry.Surface.AlgebraicDimension.One.Verticality
public import ComplexGeometry.Fibration.Curve.CurveMapDescent
public import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import Mathlib.Analysis.CStarAlgebra.Classes
public import ComplexGeometry.Fibration.Connected.GeneralFibers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Curve.SerreDuality.Basic
public import ComplexGeometry.LineBundle.Chern.Operations
public import ComplexGeometry.LineBundle.Euler.TensorAdditivity
public import ComplexGeometry.Manifold.Topology.RealEmbedding
public import ComplexGeometry.Manifold.Topology.SmoothRetraction
public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
public import ComplexGeometry.Sheaf.Open.Restriction.OpenCohomologyGerm
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionDifferential
public import ComplexGeometry.Surface.Intersection.Euler.LocalProduct
public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import TauCeti.Analysis.Normed.Module.Connected

/-!
# Uniqueness of a connected fibration on a surface of algebraic dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1)

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)

include hp ha hq

variable (d : finrank ℂ E = 2) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

include d hc

omit [T2Space X] in
/-- Every map to a compact curve descends, with no regularity
condition on the fibers. -/
theorem existsUnique_curve_factor_of_algebraicDimension_le_one :
    ∃! g : B → C, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ g ∘ p = q := by
  let := infinite_curve B
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hs : Surjective p := fun y ↦ (hc y).nonempty
  exact existsUnique_descend_to_curve hp (isOpenMap_of_surjective_to_curve hp hs) hs hq
    fun _ _ ↦ eq_of_same_fiber_of_algebraicDimension_le_one hp ha hq hc

omit [T2Space X] in
/-- The isomorphism of bases is uniquely determined by the projections. -/
theorem existsUnique_curve_equiv_of_algebraicDimension_le_one (ht : ∀ z, IsConnected (q ⁻¹' {z})) :
    ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x := by
  obtain ⟨g,⟨hg,he⟩,_⟩ := existsUnique_curve_factor_of_algebraicDimension_le_one hp ha hq d hc
  obtain ⟨f,⟨hf,hd⟩,_⟩ := existsUnique_curve_factor_of_algebraicDimension_le_one hq ha hp d ht
  have hs : Surjective p := fun y ↦ (hc y).nonempty
  have hr : Surjective q := fun y ↦ (ht y).nonempty
  have hl : LeftInverse f g := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact (congrArg f (congrFun he x)).trans (congrFun hd x)
  have hi : RightInverse f g := by
    intro z
    obtain ⟨x,rfl⟩ := hr z
    exact (congrArg g (congrFun hd x)).trans (congrFun he x)
  let φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C :=
    { toEquiv := ⟨g,f,hl,hi⟩
      contMDiff_toFun := hg
      contMDiff_invFun := hf }
  refine ⟨φ,congrFun he,fun ψ hψ ↦ Diffeomorph.ext ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact (hψ x).trans (congrFun he x).symm

end ComplexGeometry
