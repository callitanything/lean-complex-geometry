module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
import ComplexGeometry.Manifold.Hermitian.BundleCoordinatesInternal
public import ComplexGeometry.Manifold.Hermitian.Decomposition
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Bundle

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

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexGeometry.ANNSComparison
open TopologicalSpace HolBundle HolBundle.Presentation FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : HermitianMetric E M)
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r : ℕ} (hf : HasFrames E M N r)
  (h : (framedBundle E M (modelCoordinates E) N hf).data.Metric)

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E


section Presentation

variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (ComplexTangent.H r) V)]
  {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V r} (h : P.Metric)

/-- **The orthogonal decomposition with coefficients in a bundle.** -/
theorem presentation_decomposition (p q : ℕ) :
    let G := g.toFundamental
    FiniteDimensional ℂ (Hodge.harmonic G h p q) ∧
      IsCompl (Hodge.harmonic G h p q) (Hodge.exactForms P p q ⊔ Hodge.coexactForms G h p q) ∧
      Disjoint (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.exactForms P p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) := by
  exact presentation_decomposition_of_coordinates 𝐞 g.toFundamental h p q

end Presentation

/-- **The orthogonal decomposition for a locally free sheaf**, with values in the bundle recovered
from its frames. The adjoint identity is `l2_dbar`. -/
theorem bundle_decomposition (p q : ℕ) :
    let P := (framedBundle E M 𝐞 N hf).data
    let G := g.toFundamental
    FiniteDimensional ℂ (Hodge.harmonic G h p q) ∧
      IsCompl (Hodge.harmonic G h p q) (Hodge.exactForms P p q ⊔ Hodge.coexactForms G h p q) ∧
      Disjoint (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.exactForms P p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) :=
  bundle_decomposition_of_coordinates (e := 𝐞) hf g.toFundamental h p q

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- By definition, scalar harmonic forms correspond under `formEquiv` to the harmonic forms with
values in the product presentation of the trivial line bundle, for its constant metric. -/
theorem mem_harmonicForms_iff {p q : ℕ} (φ : typedForms E M p q) :
    φ ∈ g.harmonicForms p q ↔ (formEquiv 𝐞 p q).symm φ ∈
      Hodge.harmonic g.toFundamental (constantMetric E M) p q :=
  Submodule.mem_map_equiv _

end ComplexGeometry.HermitianMetric
