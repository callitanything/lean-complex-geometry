module

public import ComplexGeometryHRR.ChernWeil.LineClass
public import ComplexGeometry.LineBundle.Chern.OneOneClass

/-!
# The type of the first Chern class

On a compact connected complex manifold the first Chern class of a holomorphic line bundle has type
`(1, 1)`. With the Lefschetz theorem on `(1, 1)`-classes this describes the first Chern classes of
holomorphic line bundles among all integral classes of degree two.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular
open ComplexGeometry.SurfaceAnalysis.Curvature ANNS.AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- On a compact connected Hausdorff complex manifold, the complex curvature form of a metric on
`L`, divided by $2\pi$, represents the image of `L.firstChernLift` in complex de Rham cohomology. -/
theorem deRhamClass_complexCurvatureForm {L : LineCocycle E M ι} (a : Weight L) :
    (2 * Real.pi : ℂ)⁻¹ • deRhamClass E M 2 (complexCurvatureForm a) =
      integralDeRhamClass E L.firstChernLift := by
  refine (complexDeRhamPeriodEquiv E M 2).injective (AddMonoidHom.ext fun u ↦ ?_)
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (chains M) 2 u
  rw [period_integralDeRhamClass, singularKronecker_integralEvaluationEquiv,
    L.kronecker_firstChernLift]
  exact period_complexCurvatureForm a z

/-- **First Chern classes have type `(1, 1)`.** -/
theorem integralDeRhamClass_firstChern_mem_hodgePiece (L : LineCocycle E M ι) :
    integralDeRhamClass E L.firstChernLift ∈ hodgePiece E M 2 1 1 := by
  obtain ⟨a⟩ := weight_exists (L := L)
  have ht : (complexCurvatureForm a).val.IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 :=
    HermitianMetric.isOfType_one_one_of_invariant a.form fun x v w ↦ a.invariant x v w
  rw [← deRhamClass_complexCurvatureForm a]
  exact Submodule.smul_mem _ _ ((mem_hodgePiece (by norm_num)).mpr ⟨_, ht, rfl⟩)

/-- **The Lefschetz theorem on `(1, 1)`-classes, as an equivalence.** -/
theorem exists_firstChern_iff_mem_hodgePiece (c : IntegralCohomology M 2) :
    (∃ L : LineCocycle E M M, L.firstChernLift = c) ↔
      integralDeRhamClass E c ∈ hodgePiece E M 2 1 1 := by
  refine ⟨?_, lefschetz_one_one c⟩
  rintro ⟨L, rfl⟩
  exact integralDeRhamClass_firstChern_mem_hodgePiece L

end IndexInterop.ChernWeil
