module

import ComplexGeometry.Divisor.Component.ComponentLocus
public import ComplexGeometry.Divisor.Component.ComponentSections
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Meridians defined by transverse disks on the reduced support
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Positive meridians centered on a component of the deleted hypersurface.
The arc is transverse to the full support, so it misses all other components
at its center. No equation or line is part of the definition. -/
def componentMeridians (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) (V : Opens M) (S : Set M) : Set (FirstHomology V) :=
  {u | ∃ d : ℂ → M, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
    d 0 ∈ S ∧ IsTransverseArc E Z d ∧
    ∃ j : C(UpperDisc.disc, V), (∀ z, (j z).val = d z.val) ∧ UpperDisc.meridian j = u}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} (D : ComponentSections E Z) {V : Opens M}

theorem ComponentSections.meridians_eq (i : analyticComponents E Z) :
    transverseMeridians D.line D.sectionAt V i = componentMeridians E Z V i.val := by
  ext u
  constructor
  · rintro ⟨d, hd, hi, hk, j, hj, hju⟩
    have hd0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 :=
      hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    obtain ⟨hx, ht⟩ := (D.transverse_iff i hd0).mp ⟨hi, hk⟩
    exact ⟨d, hd, hx, ht, j, hj, hju⟩
  · rintro ⟨d, hd, hx, ht, j, hj, hju⟩
    have hd0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 :=
      hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    obtain ⟨hi, hk⟩ := (D.transverse_iff i hd0).mpr ⟨hx, ht⟩
    exact ⟨d, hd, hi, hk, j, hj, hju⟩

theorem ComponentSections.nonzero (hv : ∀ x, x ∈ V ↔ x ∉ Z) (x : M) :
    x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := by
  exact (hv x).trans (D.notMem_iff x)

theorem ComponentSections.subset_closure (hv : ∀ x, x ∈ V ↔ x ∉ Z) :
    (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := by
  rw [D.dense]
  intro x hx
  by_contra hxZ
  exact hx ((hv x).mpr hxZ)

end ComplexGeometry
