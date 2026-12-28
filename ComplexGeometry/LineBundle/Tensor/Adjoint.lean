module

public import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Moving a tensor factor into a Hom line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ) {N : LineCocycle E M ν}

def tensorHomInsertion : K.Iso (L.homLine (L.tensor K)) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    change K.factor (K.indexAt y) (K.indexAt x) y =
      (L.factor (L.indexAt y) (L.indexAt x) y) ^ (-1 : ℤ) *
        (L.factor (L.indexAt y) (L.indexAt x) y * K.factor (K.indexAt y) (K.indexAt x) y)
    simp [zpow_neg, hn]
  )

@[simp] theorem tensorHomInsertion_apply (x : M) :
    (L.tensorHomInsertion K).hom.val x = 1 := by
  rfl

variable {L K}

/-- Regard the second factor as the line of multipliers. -/
def Iso.toHomLine (φ : (L.tensor N).Iso K) : N.Iso (L.homLine K) :=
  (L.tensorHomInsertion N).trans ((Iso.refl (L.power (-1))).tensor φ)

@[simp] theorem Iso.toHomLine_apply (φ : (L.tensor N).Iso K) (x : M) :
    φ.toHomLine.hom.val x = φ.hom.val x := by
  simp [Iso.toHomLine, Iso.trans_hom_apply, Iso.tensor, Iso.refl]

theorem Iso.toHomLine_map (φ : (L.tensor N).Iso K) (s : L.sections) (u : N.sections) :
    (show L.Hom K from φ.toHomLine.sectionsEquiv u).mapSections s =
      φ.sectionsEquiv (L.tensorSections N s u) := by
  apply Subtype.ext
  funext x
  simp [Hom.mapSections_apply, Iso.sectionsEquiv_apply, tensorSections, mul_assoc, mul_comm]

end ComplexGeometry.LineCocycle
