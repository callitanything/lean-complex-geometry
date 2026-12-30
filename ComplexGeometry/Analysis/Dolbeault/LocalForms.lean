module

public import ComplexGeometry.Analysis.Dolbeault.SmoothCoordinates

/-!
# Local forms from smooth coordinate functions
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.FormTopology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.DolCoordinates

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {p q : ℕ}

/-- Restrict smooth slot coordinates to the display domain using zero extension. -/
def localForm (a : P.Display) (f : H a.dim → Slot a.dim r p q → ℂ)
    (hf : ContDiffOn ℝ ∞ f (a.domain : Set (H a.dim))) : P.Form a.base p q :=
  formOfCoeffs a p q (fun i ↦ ⟨(a.domain : Set (H a.dim)).indicator (fun z ↦ f z i),
    ((contDiffOn_pi.mp hf) i).congr (fun _ hz ↦ Set.indicator_of_mem hz _),
    fun _ hz ↦ Set.indicator_of_notMem hz _⟩)

theorem eval_localForm (a : P.Display) (f : H a.dim → Slot a.dim r p q → ℂ)
    (hf : ContDiffOn ℝ ∞ f (a.domain : Set (H a.dim))) (x : X) (hx : x ∈ a.base) :
    eval a x (localForm a f hf) = f (a.e x) := by
  funext i
  unfold localForm
  rw [eval_formOfCoeffs a x hx]
  change (a.domain : Set (H a.dim)).indicator (fun z ↦ f z i) (a.e x) = f (a.e x) i
  exact Set.indicator_of_mem (a.to_domain hx) _

end ComplexGeometry.DolCoordinates
