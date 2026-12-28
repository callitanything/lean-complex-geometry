module

public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.LineBundle.Tensor.Evaluation

/-!
# Recovering the tensor isomorphism from the line of multipliers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

namespace LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- Tensor an isomorphism to a line of multipliers with its source. -/
def Iso.ofHomLine (φ : N.Iso (L.homLine K)) : (L.tensor N).Iso K :=
  ((Iso.refl L).tensor φ).trans (L.tensorHomIso K)

@[simp] theorem Iso.ofHomLine_apply (φ : N.Iso (L.homLine K)) (x : M) :
    φ.ofHomLine.hom.val x = φ.hom.val x := by
  simp [Iso.ofHomLine, Iso.trans_hom_apply, Iso.tensor, Iso.refl]

@[simp] theorem Iso.toHomLine_ofHomLine_sections (φ : N.Iso (L.homLine K)) (u : N.sections) :
    φ.ofHomLine.toHomLine.sectionsEquiv u = φ.sectionsEquiv u := by
  apply Subtype.ext
  funext x
  simp [Iso.sectionsEquiv_apply]

end LineCocycle

end ComplexGeometry
