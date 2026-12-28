module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectLineHom
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Global sections of a line presenting a direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

namespace LineCocycle

variable {E F ι ν : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E X ν}
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

/-- Global sections of a line presenting a direct image, by the
adjunction for maps out of the trivial line. -/
def directSectionsEquiv : A.sections ≃ₗ[ℂ] K.sections :=
  (A.sectionsEquivHom.trans ((trivial F B).directLineHomEquiv hp α)).trans
    K.sectionsEquivHom.symm

theorem directSectionsEquiv_apply (s : A.sections) (x : X) :
    (directSectionsEquiv hp α s).val x = (evaluationHom hp α.hom).val x * s.val (p x) := by
  rfl

end LineCocycle

end ComplexGeometry
