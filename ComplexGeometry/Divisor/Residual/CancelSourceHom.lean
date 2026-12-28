module

public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.LineBundle.Tensor.Map
public import ComplexGeometry.LineBundle.Morphism.DivisibilityOn

/-!
# Comparison of two residual divisors after adding the same divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

theorem DividesSection.mapSections {N : LineCocycle E X ν} {f : N.Hom K} {g : N.Hom L}
    (h : DividesSection f g) (r : N.sections) :
    DividesSection (f.mapSections r) (g.mapSections r) := by
  obtain ⟨u,hu⟩ := h
  let p := ((N.tensorHomIso L).hom.comp (u.tensorLeft N)).comp (N.tensorHomIso K).symm.hom
  refine ⟨p,Subtype.ext (funext fun x ↦ ?_)⟩
  have hh := congrFun (congrArg Subtype.val hu) x
  simp only [Hom.mapSections_apply] at hh
  simp [p,Hom.mapSections_apply,Hom.comp_apply,Iso.symm_hom_apply,← mul_assoc,hh]

end LineCocycle

end ComplexGeometry
