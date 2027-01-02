module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame
public import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle
public import ComplexGeometry.Manifold.Canonical.Coordinates.Transition
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal

/-!
# The canonical bundle as a line cocycle

The preferred frames and the directions of transition are those already
used for `canonicalPower`. On an open the ambient and inherited atlases
have different index types. Their spaces of sections still agree.
-/

public noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The canonical bundle presented by the determinant cocycle. -/
@[expose] def canonicalLine : LineCocycle E M M where
  domain := chartOpen E
  indexAt := id
  mem_domain := mem_chartOpen_self E
  factor := transition E
  regular := contMDiffOn_transition
  self _ _ hx := transition_self hx
  comp _ _ _ _ hi hj hk := transition_comp hi hj hk

/-- Global sections of each signed canonical power agree with the canonical power representation. -/
theorem canonicalLine_sections (m : ℤ) :
    ((canonicalLine E M).power m).sections = canonicalPower E M m := by
  rfl

theorem canonicalLine_bundleCore (m : ℤ) :
    ((canonicalLine E M).power m).bundleCore = powerBundleCore E M m := by
  rfl

theorem canonicalLine_sectionsEquiv (m : ℤ) :
    ((canonicalLine E M).power m).sectionsEquiv = powerSectionsEquiv E M m := by
  rfl

/-- Sections of each signed canonical power on an open set agree with the canonical power representation. -/
theorem canonicalLine_sectionsOn (m : ℤ) (U : Opens M) :
    ((canonicalLine E M).power m).sectionsOn U = canonicalPower E U m := by
  ext f
  rw [LineCocycle.mem_sections_iff_at_index, mem_canonicalPower_iff_at_self]
  constructor
  · intro h x
    have hh := h x
    apply hh.congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change transition E y x y ^ m * f y = transition E y.val x.val y.val ^ m * f y
    rw [transition_subtypeVal hy]
  · intro h x
    apply (h x).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change transition E y.val x.val y.val ^ m * f y = transition E y x y ^ m * f y
    rw [transition_subtypeVal hy]

variable {E M}

/-- Twisting by a signed canonical power. -/
abbrev LineCocycle.twist {ι : Type*} (L : LineCocycle E M ι) (m : ℤ) :
    LineCocycle E M (ι × M) :=
  L.tensor ((canonicalLine E M).power m)

end ComplexGeometry
