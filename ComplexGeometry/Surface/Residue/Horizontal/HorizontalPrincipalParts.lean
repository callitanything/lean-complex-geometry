module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
public import ComplexGeometry.Manifold.Embedding.SliceAtlas
public import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
public import ComplexGeometry.Divisor.Hypersurface.Cartier
public import ComplexGeometry.Surface.Residue.Evaluation.FiberPrincipalParts
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Boundary
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection

/-!
# The principal parts boundary for a smooth horizontal curve in its embedded atlas
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory LineCocycle LineCocycle.IsDefiningSection

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {D : Set X} (hD : IsSmoothHorizontalCurve E p D)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)

namespace IsSmoothHorizontalCurve

omit [TopologicalSpace B] [ChartedSpace ℂ B] in
theorem defining :
    IsDefiningSection (hD.smooth.canonicalSection) (range (Subtype.val : D → X)) := by
  rw [Subtype.range_coe]
  exact hD.smooth.isDefiningSection

/-- The boundary using the divisor line of the horizontal curve itself. -/
def boundary :
    letI := hD.smooth.embeddedAtlas.chartedSpace
    let j := hD.smooth.embeddedAtlas.contMDiff_val
    (holomorphicPushforward hp).obj ((holomorphicPushforward j).obj
      ((hD.smooth.line).pullback j).moduleSheaf) ⟶ holomorphicFirstDirectImage hp := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  exact principalPartsBoundary hD.smooth.embeddedAtlas.contMDiff_val hD.defining
    hD.smooth.closed.isClosedEmbedding_subtypeVal hD.smooth.embeddedAtlas.injective_mfderiv_val hp

theorem eventually_surjective_boundary [T2Space X] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
    (hpr : IsProperMap p) (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
    (hv : Subsingleton (moduleCohomology
      (divisorModule (fiberDivisorSection hp b) (hD.smooth.line)) 1)) :
    ∀ᶠ y in 𝓝 b, Surjective (moduleStalkMap y (hD.boundary hp)) := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  exact eventually_surjective_principalPartsBoundary hD.smooth.embeddedAtlas.contMDiff_val
    hD.defining hD.smooth.closed.isClosedEmbedding_subtypeVal
    hD.smooth.embeddedAtlas.injective_mfderiv_val hp hpr b hc hv

end IsSmoothHorizontalCurve

end ComplexGeometry
