module

import ComplexGeometry.LineBundle.Log.Period.LogCountable
public import Mathlib.Analysis.Real.Cardinality
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Vanishing from countably many exponential classes
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]

/-- All complex multiples are represented by transition logarithms.
If their line bundles occupy countably many isomorphism classes,
the original additive class vanishes. -/
theorem eq_zero_of_countable_picardClasses
    (hb : firstBettiNumber M ≠ ⊤) {x : holomorphicCohomology E M 1}
    {L : ℂ → LineCocycle E M M} (u : ∀ z, (L z).LogAtlas)
    (hu : ∀ z, (u z).holomorphicClass = z • x)
    (h : (Set.range fun z ↦ (L z).picardClass).Countable) :
    x = 0 := by
  classical
  by_contra hx
  let T (a : PicardGroup E M) : Set (holomorphicCohomology E M 1) :=
    { y | ∃ (I : Type) (A : LineCocycle E M I) (w : A.LogAtlas),
      A.picardClass = a ∧ w.holomorphicClass = y }
  have hT : (⋃ a ∈ Set.range (fun z ↦ (L z).picardClass), T a).Countable :=
    h.biUnion (fun a _ ↦ countable_holomorphicClasses_of_picardClass_eq hb a)
  have hmul : (Set.range (fun z : ℂ ↦ z • x)).Countable := by
    apply hT.mono
    rintro y ⟨z, rfl⟩
    refine Set.mem_iUnion.mpr ⟨(L z).picardClass, ?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨z, rfl⟩, ?_⟩
    exact ⟨M, L z, u z, rfl, hu z⟩
  have hr : (Set.range (fun r : ℝ ↦ (r : ℂ) • x)).Countable := by
    apply hmul.mono
    rintro y ⟨r, rfl⟩
    exact ⟨(r : ℂ), rfl⟩
  have hi : Function.Injective (fun r : ℝ ↦ (r : ℂ) • x) := by
    intro r s he
    exact Complex.ofReal_injective ((smul_left_injective ℂ hx) he)
  have hc : (Set.univ : Set ℝ).Countable :=
    Set.countable_of_injective_of_countable_image hi.injOn (by
      simpa only [Set.image_univ] using hr)
  exact Cardinal.not_countable_real hc

end LineCocycle.LogAtlas

end ComplexGeometry
