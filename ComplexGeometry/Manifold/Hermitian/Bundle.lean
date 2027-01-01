module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
import ComplexGeometry.Manifold.Hermitian.BundleCoordinatesInternal
public import ComplexGeometry.Manifold.Hermitian.Decomposition
public import ComplexGeometry.Sheaf.Dolbeault.Bundle

/-!
# The orthogonal decomposition for forms with values in a bundle

On a compact complex manifold with a Hermitian metric, let a holomorphic vector bundle with a
metric be given in coordinate displays. The forms of type `(p, q)` with values in the bundle are
the orthogonal direct sum of the harmonic forms, the image of `∂̄` and the image of its adjoint.

This applies to the bundle recovered from local frames of a sheaf of modules, and to the product
presentation of the trivial line bundle with its constant metric. The second case is the
decomposition of scalar forms, by `mem_harmonicForms_iff`, `map_exactForms` and `map_coexactForms`.
The isomorphism of the product presentation with the bundle recovered from a frame of the structure
sheaf is not proved here.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The Hodge decomposition of a complex vector space relative to an orthogonality relation
on its subspaces. The harmonic summand is finite-dimensional, and the three summands form
a direct sum. Orthogonality is asserted for the three pairs in the order given. -/
structure ComplexGeometry.IsHodgeDecomposition {F : Type*} [AddCommGroup F] [Module ℂ F]
    (harmonic exactForms coexactForms : Submodule ℂ F)
    (orthogonal : Submodule ℂ F → Submodule ℂ F → Prop) : Prop where
  /-- The harmonic forms are finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ harmonic
  /-- Harmonic forms complement the sum of exact and coexact forms. -/
  isCompl : IsCompl harmonic (exactForms ⊔ coexactForms)
  /-- Exact and coexact forms are disjoint. -/
  disjointExactCoexact : Disjoint exactForms coexactForms
  /-- Harmonic forms are orthogonal to exact forms. -/
  harmonicOrthogonalExact : orthogonal harmonic exactForms
  /-- Harmonic forms are orthogonal to coexact forms. -/
  harmonicOrthogonalCoexact : orthogonal harmonic coexactForms
  /-- Exact forms are orthogonal to coexact forms. -/
  exactOrthogonalCoexact : orthogonal exactForms coexactForms

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexGeometry.ANNSComparison
open TopologicalSpace HolBundle HolBundle.Presentation FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : HermitianMetric E M)
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
  (h : BundleMetric E M N hf)

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

/-- Harmonic bundle-valued forms for the metrics on the manifold and bundle. -/
abbrev bundleHarmonicForms (p q : ℕ) : Submodule ℂ (bundleForms E M N hf p q) :=
  Hodge.harmonic g.toFundamental h p q


section Presentation

variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (Fin r → ℂ) V)]
  {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V r} (h : P.Metric)

/-- The Hodge decomposition of bundle-valued forms of type `(p, q)` on a compact Hausdorff
manifold with its Borel measurable structure. The bundle is presented in the fixed coordinate
atlas. The two metrics determine the harmonic forms, the coexact forms, and the orthogonality
relation in `IsHodgeDecomposition`. The model and manifold lie in `Type`, as in `HermitianMetric`
and `toFundamental`. -/
abbrev BundleHodgeDecomposition (g : HermitianMetric E M) (h : P.Metric) (p q : ℕ) : Prop :=
  IsHodgeDecomposition (Hodge.harmonic g.toFundamental h p q) (Hodge.exactForms P p q)
    (Hodge.coexactForms g.toFundamental h p q) (Hodge.Orthogonal g.toFundamental h p q)

/-- The orthogonal decomposition with coefficients in a bundle on a compact Hausdorff manifold.
A Borel measurable structure and metrics on the manifold and the bundle are supplied. -/
theorem presentation_decomposition (p q : ℕ) : BundleHodgeDecomposition g h p q := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ :=
    presentation_decomposition_of_coordinates 𝐞 g.toFundamental h p q
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩

end Presentation

/-- **The orthogonal decomposition for a locally free sheaf**, with values in the bundle recovered
from its frames on a compact Hausdorff manifold. A Borel measurable structure and metrics on the
manifold and the bundle are supplied. The adjoint identity is `l2_dbar`. -/
theorem bundle_decomposition (p q : ℕ) : BundleHodgeDecomposition g h p q :=
  presentation_decomposition g h p q

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- By definition, scalar harmonic forms correspond under `formEquiv` to the harmonic forms with
values in the product presentation of the trivial line bundle, for its constant metric. -/
theorem mem_harmonicForms_iff {p q : ℕ} (φ : typedForms E M p q) :
    φ ∈ g.harmonicForms p q ↔ (formEquiv 𝐞 p q).symm φ ∈
      Hodge.harmonic g.toFundamental (constantMetric E M) p q :=
  Submodule.mem_map_equiv _

end ComplexGeometry.HermitianMetric
