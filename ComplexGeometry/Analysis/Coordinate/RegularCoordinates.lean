module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Straightening a scalar analytic submersion near a point

The first coordinate is the function itself, without multiplication by a
unit. This choice retains the positive order along transverse slices.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_regular_coordinates {g : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ g x) (hd : fderiv ℂ g x ≠ 0) :
    ∃ (P : Submodule ℂ E) (e : OpenPartialHomeomorph E (ℂ × P)),
      x ∈ e.source ∧ AnalyticAt ℂ e x ∧ AnalyticAt ℂ e.symm (e x) ∧
      ∀ y ∈ e.source, (e y).1 = g y := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let L := fderiv ℂ g x
  have hL : L ≠ 0 := hd
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra h
    apply hL
    ext y
    simpa using (not_exists.mp h y)
  let v : E := (L w)⁻¹ • w
  have hv : L v = 1 := by simp [v, hw]
  let P : Submodule ℂ E := L.ker
  let T : E ≃ₗ[ℂ] ℂ × P :=
    { toFun := fun y ↦ (L y, ⟨y - (L y) • v, by
        change L (y - (L y) • v) = 0
        simp [hv]⟩)
      invFun := fun p ↦ p.2.val + p.1 • v
      left_inv := by intro y; simp
      right_inv := by
        rintro ⟨z,p⟩
        have hp : L p.val = 0 := p.property
        apply Prod.ext
        · simp [hp, hv]
        · apply Subtype.ext
          simp [hp, hv]
      map_add' := by
        intro y z
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp [add_smul]
          abel
      map_smul' := by
        intro c y
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp [smul_sub, smul_smul] }
  let C : E ≃L[ℂ] ℂ × P := T.toContinuousLinearEquiv
  let A : E → E := fun y ↦ y + (g y - L y) • v
  have hA (y : E) : L (A y) = g y := by simp [A, hv]
  have han : AnalyticAt ℂ A x :=
    (analyticAt_id (𝕜 := ℂ)).add ((ha.sub (L.analyticAt x)).smul analyticAt_const)
  have hder : fderiv ℂ A x = ContinuousLinearMap.id ℂ E := by
    have hh := (ha.hasStrictFDerivAt.hasFDerivAt.sub L.hasFDerivAt).smul_const v
    have hh' : HasFDerivAt A _ x := (hasFDerivAt_id x).add hh
    simpa [L] using hh'.fderiv
  have hstrict : HasStrictFDerivAt A (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) x := by
    simpa [hder] using han.hasStrictFDerivAt
  let F : E → ℂ × P := C ∘ A
  have hf : AnalyticAt ℂ F x := (C.toContinuousLinearMap.analyticAt (A x)).comp han
  have hfder : fderiv ℂ F x = C := by
    have hh := C.hasFDerivAt.comp x hstrict.hasFDerivAt
    simpa [F] using hh.fderiv
  let hs : HasStrictFDerivAt F (C : E →L[ℂ] ℂ × P) x := by
    simpa [hfder] using hf.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph F
  have hex : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨P, e, hex, hf, ?_, ?_⟩
  · apply e.analyticAt_symm' (i := C) hex
    · exact hf
    · exact hfder
  · intro y hy
    change (C (A y)).1 = g y
    exact hA y

end ComplexGeometry
