module

import ComplexGeometry.Analysis.Dolbeault.ChartSmooth
import ComplexGeometry.Analysis.Dolbeault.SmoothCoordinates
import ComplexGeometry.Manifold.Smooth.FiniteOperator
public import ComplexGeometry.Analysis.Dolbeault.PointCoordinates
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas

/-!
# Fixed-dimensional displays and smooth coordinate maps
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open scoped ContDiff Manifold Classical

namespace ComplexGeometry.DolCoordinates

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

/-- The distinguished chart at a point paired with a frame through that point. -/
def fixedDisplay (x : X) : P.Display :=
  P.display ⟨n, b.coord x⟩ (b.admitted x) (P.localFrame (P.cover x).choose)

theorem fixedDisplay_mem (x : X) : x ∈ (fixedDisplay b P x).base :=
  ⟨b.mem x, (P.cover x).choose_spec⟩

theorem fixedDisplay_dim (x : X) : (fixedDisplay b P x).dim = n := rfl

/-- The distinguished displays cover the base. -/
theorem fixedDisplay_cover : ∀ x : X, ∃ y : X, x ∈ (fixedDisplay b P y).base :=
  fun x ↦ ⟨x, fixedDisplay_mem b P x⟩


variable {P} {U : Opens X} {p q : ℕ}

/-- Point coordinates vary smoothly on the intersection of their display and domain. -/
theorem eval_contMDiffOn (a : P.Display) (v : P.Form U p q) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,Slot a.dim r p q → ℂ) ∞
      (fun x ↦ eval a x v) ((a.cut U).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  apply (DolbeaultRealAtlas.contMDiffOn_iff_display b (a.cut U) _).mpr
  change ContDiffOn ℝ ∞ (fun z : H a.dim ↦ eval a (a.e.symm z) v)
    {z : H a.dim | z ∈ a.e.target ∧ a.e.symm z ∈ a.base ∧ a.e.symm z ∈ U}
  exact eval_contDiffOn a v

/-- The point transition, regarded as a continuous complex-linear map. -/
def transitionCLM (a c : P.Display) (p q : ℕ) (x : X) :
    (Slot c.dim r p q → ℂ) →L[ℂ] (Slot a.dim r p q → ℂ) :=
  (transition a c x p q).toContinuousLinearMap

@[simp] theorem transitionCLM_apply (a c : P.Display) (p q : ℕ) (x : X)
    (w : Slot c.dim r p q → ℂ) : transitionCLM a c p q x w = transition a c x p q w := rfl

/-- The full operator-valued transition is smooth on the overlap. -/
theorem transitionCLM_contMDiffOn (a c : P.Display) (p q : ℕ) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
      𝓘(ℝ,(Slot c.dim r p q → ℂ) →L[ℂ] (Slot a.dim r p q → ℂ)) ∞
      (transitionCLM a c p q) ((a.cut c.base).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  apply (ComplexGeometry.contMDiffOn_complexCLM_iff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)).mpr
  intro w
  apply (DolbeaultRealAtlas.contMDiffOn_iff_display b (a.cut c.base) _).mpr
  change ContDiffOn ℝ ∞ (fun z : H a.dim ↦ transition a c (a.e.symm z) p q w)
    {z : H a.dim | z ∈ a.e.target ∧ a.e.symm z ∈ a.base ∧ a.e.symm z ∈ c.base}
  exact transition_contDiffOn a c w

end ComplexGeometry.DolCoordinates
