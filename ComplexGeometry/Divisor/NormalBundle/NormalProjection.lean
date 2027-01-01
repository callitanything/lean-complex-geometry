module

public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Fibration.RegularFiber.FiberDifferential
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A line presented as a quotient of the ambient tangent spaces

At each point the tangent map is read in the preferred charts and
the line in its preferred frame. Holomorphicity is tested by projecting
constant vectors in one fixed ambient chart into a fixed local line frame.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E X M ι κ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The projected coordinates in a single pair of local frames near `a`. -/
def normalChart (L : LineCocycle F X ι) (i : X → M) (p : X → E →ₗ[ℂ] ℂ)
    (a x : X) : E →ₗ[ℂ] ℂ :=
  L.factor (L.indexAt x) (L.indexAt a) x • ((p x).comp
    (tangentCoordChange 𝓘(ℂ,E) (i a) (i x) (i x)).toLinearMap)

/-- A holomorphic projection to a line whose kernel is the image of the
tangent map. For an immersion this presents its normal line. -/
structure NormalProjection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] (i : X → M) (L : LineCocycle F X ι) where
  /-- The pointwise quotient map from the ambient model to the normal line. -/
  project : X → E →ₗ[ℂ] ℂ
  surjective : ∀ x, Surjective (project x)
  ker : ∀ x, (project x).ker = (modelDifferential F E i x).range
  regular : ∀ a v, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞
    (fun x ↦ normalChart L i project a x v) a

namespace NormalProjection

variable {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)

theorem comp_eq_zero (x : X) : (P.project x).comp (modelDifferential F E i x) = 0 := by
  apply LinearMap.ext
  intro v
  change P.project x (modelDifferential F E i x v) = 0
  rw [← LinearMap.mem_ker,P.ker]
  exact LinearMap.mem_range_self _ _

/-- Fiberwise identification with the quotient by the tangent space. -/
def quotientEquiv (x : X) : (E ⧸ (modelDifferential F E i x).range) ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq _ _ (P.ker x).symm).trans
    ((P.project x).quotKerEquivOfSurjective (P.surjective x))

@[simp]
theorem quotientEquiv_mk (x : X) (v : E) :
    P.quotientEquiv x (Submodule.Quotient.mk v) = P.project x v := by
  simp only [quotientEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end NormalProjection

end ComplexGeometry
