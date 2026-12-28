module

public import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Evaluating the Hom line on its source
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ) {N : LineCocycle E M ν}

def tensorHomIso : (L.tensor (L.homLine K)).Iso K :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    simp [homLine, tensor, power, hn]
  )

@[simp] theorem tensorHomIso_apply (x : M) : (L.tensorHomIso K).hom.val x = 1 := by
  rfl

variable {L K}

/-- Transport a multiplier across an isomorphism of its source. -/
def Iso.homLineCongr (e : L.Iso N) (K : LineCocycle E M κ) :
    (L.homLine K).Iso (N.homLine K) :=
  (e.power (-1)).tensor (Iso.refl K)

theorem Iso.homLineCongr_apply (e : L.Iso N) (a : L.Hom K) (x : M) :
    ((e.homLineCongr K).sectionsEquiv a).val x = a.val x / e.hom.val x := by
  simp [Iso.homLineCongr, Iso.sectionsEquiv_apply, Iso.tensor, Iso.power, Iso.refl, div_eq_mul_inv,
    mul_comm]

theorem Iso.homLineCongr_map (e : L.Iso N) {a : L.Hom K} {b : N.Hom K}
    (h : b.comp e.hom = a) : (e.homLineCongr K).sectionsEquiv a = b := by
  apply Subtype.ext
  funext x
  rw [Iso.homLineCongr_apply]
  have hh := congrFun (congrArg Subtype.val h) x
  simp only [Hom.comp_apply] at hh
  exact (div_eq_iff (e.ne_zero x)).mpr hh.symm

end ComplexGeometry.LineCocycle
