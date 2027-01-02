module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import ComplexGeometry.Algebra.AlternatingForm.PlaneArea
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ComplexGeometry.Surface.OneForm.Wedge

/-!
# The exterior differential in a complex plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : Basis (Fin 2) ℂ E)

/-- Coefficient of the exterior derivative in the given ordered basis. -/
def exterior (α : E → E →L[ℂ] ℂ) (x : E) : ℂ :=
  fderiv ℂ α x (e 0) (e 1) - fderiv ℂ α x (e 1) (e 0)

theorem skew (b : E →L[ℂ] E →L[ℂ] ℂ) (v w : E) :
    b v w - b w v = (b (e 0) (e 1) - b (e 1) (e 0)) * planeArea e v w := by
  have hu (u : E) : u = e.coord 0 u • e 0 + e.coord 1 u • e 1 := by
    simpa only [Fin.sum_univ_two,Basis.coord_apply] using (e.sum_repr u).symm
  conv_lhs => rw [hu v,hu w]
  simp [planeArea]
  ring

variable {α β : E → E →L[ℂ] ℂ} {x : E}

theorem exterior_eq_zero_iff :
    exterior e α x = 0 ↔ ∀ v w : E, fderiv ℂ α x v w = fderiv ℂ α x w v := by
  refine ⟨fun h v w ↦ sub_eq_zero.mp ?_,fun h ↦ sub_eq_zero.mpr (h _ _)⟩
  unfold exterior at h
  rw [skew e,h,zero_mul]

theorem exterior_add (ha : DifferentiableAt ℂ α x) (hb : DifferentiableAt ℂ β x) :
    exterior e (α + β) x = exterior e α x + exterior e β x := by
  simp [exterior,fderiv_add ha hb]
  ring

theorem exterior_smul (z : ℂ) (ha : DifferentiableAt ℂ α x) :
    exterior e (z • α) x = z • exterior e α x := by
  simp [exterior,fderiv_const_smul ha,mul_sub]

theorem exterior_regular (ha : ContDiffAt ℂ ∞ α x) :
    ContDiffAt ℂ ∞ (exterior e α) x := by
  have hd := ha.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem exterior_fderiv {f : E → ℂ} (hf : ContDiffAt ℂ ∞ f x) :
    exterior e (fderiv ℂ f) x = 0 :=
  (exterior_eq_zero_iff e).2 (hf.isSymmSndFDerivAt (by simp))

end ComplexGeometry.HolomorphicDeRham
