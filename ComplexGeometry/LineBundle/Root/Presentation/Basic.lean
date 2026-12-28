module

public import ComplexGeometry.Fibration.BaseChange.Parameter.RootSectionRatio
public import ComplexGeometry.LineBundle.Root.RootCover
public import ComplexGeometry.Divisor.Reduced.ReducedSection

/-!
# A presentation of a principal divisor as a multiple of an effective divisor
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A section, a multiplicity and a trivialization of that power
in which the power of its defining section is the prescribed function. -/
structure RootPresentation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (f : M → ℂ) where
  Index : Type
  line : LineCocycle E M Index
  sectionOf : line.sections
  multiplicity : ℕ
  positive : 0 < multiplicity
  frame : (line.power multiplicity).sections
  nonzero : ∀ x, frame.val x ≠ 0
  equation : ∀ x, sectionOf.val x ^ multiplicity / frame.val x = f x

namespace RootPresentation

variable {f : M → ℂ} (D : RootPresentation E f)

/-- Reducedness refers to the chosen section before taking its power. -/
def IsReduced : Prop := D.line.IsReducedSection D.sectionOf (f ⁻¹' {0})

/-- The unramified cover on which a root of the function becomes single-valued. -/
abbrev Cover := D.line.Root D.frame D.positive D.nonzero

/-- The projection to the original manifold. -/
abbrev projection : D.Cover → M := LineCocycle.Root.base

/-- The root coordinate in the tautological frame. -/
abbrev parameter : D.Cover → ℂ := LineCocycle.Root.sectionRatio D.sectionOf

end RootPresentation

end ComplexGeometry
