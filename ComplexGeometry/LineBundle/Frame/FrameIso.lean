module

public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# A frame identifies evaluation with a line isomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

def evaluationAtFrameIso (K : LineCocycle E M κ)
    {s : L.sections} (hs : ∀ x, s.val x ≠ 0) : (L.homLine K).Iso K :=
  let e : (trivial E M).Iso L := ⟨L.sectionsEquivHom s, hs⟩
  (L.homLine K).trivialTensor.symm.trans
    ((e.tensor (Iso.refl (L.homLine K))).trans (L.tensorHomIso K))

@[simp] theorem evaluationAtFrameIso_apply (K : LineCocycle E M κ)
    {s : L.sections} (hs : ∀ x, s.val x ≠ 0) (x : M) :
    (evaluationAtFrameIso K hs).hom.val x = s.val x := by
  simp [evaluationAtFrameIso, Iso.trans_hom_apply, Iso.symm_hom_apply, trivialTensor,
    isoOfFactorEq, Iso.tensor, Iso.refl, sectionsEquivHom]

theorem evaluationAtFrameIso_map {s : L.sections} (hs : ∀ x, s.val x ≠ 0)
    (a : L.Hom K) :
    (evaluationAtFrameIso K hs).sectionsEquiv a = a.mapSections s := by
  apply Subtype.ext
  funext x
  simp [Iso.sectionsEquiv_apply, Hom.mapSections_apply, mul_comm]

end ComplexGeometry.LineCocycle
