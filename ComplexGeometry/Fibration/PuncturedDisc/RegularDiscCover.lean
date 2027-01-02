module

public import ComplexGeometry.Fibration.Tube.Disc.DiscPlaneCover
public import ComplexGeometry.Topology.FiberBundle.Exact.LocalProductLoops
public import ComplexGeometry.Topology.Plane.PlaneCover
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
public import ComplexGeometry.Fibration.Plane.OnePuncture
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.LineBundle.Chern.Operations
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Manifold.Chart.CoordinateSections
public import ComplexGeometry.Manifold.Covering.Basic
public import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel
public import ComplexGeometry.Topology.Period.Cocycle.ProductPeriod
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure

/-!
# The regular part of a disc with at most one omitted point
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] {U V : Opens B} (e : ↥U ≃ₜ ℂ)
  (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)

include e i

theorem nonempty_disc_inter : Nonempty ↥(U ⊓ V : Opens B) := by
  let x : U := e.symm (e b + 1)
  have hx : x ≠ b := by
    intro he
    have hh := congrArg e he
    simp [x] at hh
  have hxb : x.val ≠ b.val := fun he ↦ hx (Subtype.ext he)
  exact ⟨⟨x.val, x.property, i x.val x.property hxb⟩⟩

theorem nonempty_planeCover_disc_inter (a : ↥(U ⊓ V : Opens B)) :
    Nonempty (PlaneCover a) := by
  classical
  by_cases hb : b.val ∈ V
  · have heq : U ⊓ V = U := by
      apply Opens.ext
      ext y
      change (y ∈ U ∧ y ∈ V) ↔ y ∈ U
      constructor
      · exact And.left
      · intro hy
        refine ⟨hy, ?_⟩
        by_cases h : y = b.val
        · simpa [h] using hb
        · exact i y hy h
    have hs : ((U ⊓ V : Opens B) : Set B) = U := congrArg (fun T : Opens B ↦ (T : Set B)) heq
    let k : ↥(U ⊓ V : Opens B) ≃ₜ U := Homeomorph.setCongr hs
    exact PlaneCover.nonempty_of_homeomorph k a (nonempty_planeCover_disc e (k a))
  · have hw : ∀ y, y ∈ (U ⊓ V : Opens B) ↔ y ∈ U ∧ y ≠ b.val := by
      intro y
      change (y ∈ U ∧ y ∈ V) ↔ y ∈ U ∧ y ≠ b.val
      constructor
      · rintro ⟨hy, hv⟩
        refine ⟨hy, ?_⟩
        intro h
        exact hb (h ▸ hv)
      · rintro ⟨hy, hn⟩
        exact ⟨hy, i y hy hn⟩
    exact nonempty_planeCover_puncturedDisc e b hw a

theorem pathConnectedSpace_disc_inter :
    PathConnectedSpace ↥(U ⊓ V : Opens B) := by
  obtain ⟨a⟩ := nonempty_disc_inter e b i
  obtain ⟨D⟩ := nonempty_planeCover_disc_inter e b i a
  exact D.pathConnectedSpace

end ComplexGeometry
