module

import ComplexGeometry.AnalyticSet.Arc.SectionFillingDisc
import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# A disc meeting the central fiber of a surjection to a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (hs : Surjective p) (a : V)

include hv hs a in
omit [T2Space B] in
theorem exists_disc_through_fiber :
    ∃ d : ℂ → M, p (d 0) = b ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
      ∃ j : C(UpperDisc.disc, fiberTube hp.continuous V), ∀ z, (j z).val = d z.val := by
  obtain ⟨x, hx⟩ := hs b
  obtain ⟨y, hy⟩ := hs a.val
  have ha : p y ≠ b := hy ▸ (hv a.val).mp a.property
  have hn : fiberDivisorSection hp b ≠ 0 := by
    intro he
    apply ha
    apply (fiberDivisorSection_zero_iff hp b y).mp
    simp [he]
  obtain ⟨d, hd0, hd, j, hj⟩ :=
    LineCocycle.exists_filling_disk_of_section (x := x) (V := fiberTube hp.continuous V) hn (by
      intro z hz
      exact (hv (p z)).mpr (fun h ↦ hz ((fiberDivisorSection_zero_iff hp b z).mpr h)))
  exact ⟨d, hd0 ▸ hx, hd, j, hj⟩

end ComplexGeometry
