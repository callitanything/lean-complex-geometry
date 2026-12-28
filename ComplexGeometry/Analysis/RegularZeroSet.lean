module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local parametrization of a regular scalar level

Use the kernel of the derivative as the model. The change of coordinates
has identity derivative at the chosen point. No coordinate basis or
complementary subspace is part of the statement.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The nearby zeros of an analytic scalar function with a nonzero
differential are covered by an analytic parametrization in lower dimension. -/
theorem exists_parametrization_regular_zero {g : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ g x) (hx : g x = 0) (hd : fderiv ℂ g x ≠ 0) :
    ∃ (P : Submodule ℂ E) (i : P → E) (T : Set P) (V : Set E),
      Module.finrank ℂ P < Module.finrank ℂ E ∧ IsOpen T ∧ AnalyticOnNhd ℂ i T ∧
      V ∈ 𝓝 x ∧ x ∈ i '' T ∧ V ∩ g ⁻¹' {0} ⊆ i '' T ∧ i '' T ⊆ g ⁻¹' {0} := by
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
  have hv : L v = 1 := by
    simp [v, hw]
  let A : E → E := fun y ↦ y + (g y - L y) • v
  have hA (y : E) : L (A y) = g y := by
    simp [A, hv]
  have han : AnalyticAt ℂ A x := by
    exact (analyticAt_id (𝕜 := ℂ)).add ((ha.sub (L.analyticAt x)).smul analyticAt_const)
  have hder : fderiv ℂ A x = ContinuousLinearMap.id ℂ E := by
    have h := (ha.hasStrictFDerivAt.hasFDerivAt.sub L.hasFDerivAt).smul_const v
    have h' := (hasFDerivAt_id x).add h
    have hh : HasFDerivAt A _ x := h'
    simpa [L] using hh.fderiv
  let hstrict : HasStrictFDerivAt A (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) x := by
    simpa [hder] using han.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph A
  have hex : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hey : A x ∈ e.target := hstrict.image_mem_toOpenPartialHomeomorph_target
  have hai : AnalyticAt ℂ e.symm (A x) := by
    change AnalyticAt ℂ e.symm (e x)
    apply e.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℂ E) hex
    · exact han
    · exact hder
  let P : Submodule ℂ E := L.ker
  let W : Set E := e.target ∩ {y | AnalyticAt ℂ e.symm y}
  let T : Set P := Subtype.val ⁻¹' W
  let V : Set E := e.source ∩ A ⁻¹' W
  have hW : IsOpen W := e.open_target.inter (isOpen_analyticAt ℂ e.symm)
  have hAx : A x ∈ W := ⟨hey, hai⟩
  have hLT : P ≠ ⊤ := by
    intro hh
    have hw' : w ∈ P := by rw [hh]; trivial
    exact hw hw'
  refine ⟨P, fun y ↦ e.symm y.val, T, V, Submodule.finrank_lt hLT,
    hW.preimage continuous_subtypeVal, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hy.2).comp (P.subtypeL.analyticAt y)
  · exact inter_mem (e.open_source.mem_nhds hex) (han.continuousAt (hW.mem_nhds hAx))
  · let z : P := ⟨A x, by change L (A x) = 0; rw [hA, hx]⟩
    refine ⟨z, hAx, ?_⟩
    exact e.left_inv hex
  · rintro y ⟨hy, hyzero⟩
    let z : P := ⟨A y, by change L (A y) = 0; rw [hA]; exact hyzero⟩
    exact ⟨z, hy.2, e.left_inv hy.1⟩
  · rintro y ⟨z, hz, rfl⟩
    change g (e.symm z.val) = 0
    rw [← hA]
    change L (e (e.symm z.val)) = 0
    rw [e.right_inv hz.1]
    exact z.property

end ComplexGeometry
