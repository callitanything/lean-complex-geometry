module

public import ComplexGeometry.Divisor.Component.ComponentSections
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Connectedness and density of the transverse loci of component sections
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} (D : ComponentSections E Z)

namespace ComponentSections

theorem transverseLocus_eq (i : analyticComponents E Z) :
    transverseLocus D.line D.sectionAt i = i.val ∩ hypersurfaceRegularLocus E Z := by
  ext x
  constructor
  · rintro ⟨hn, d, hd0, hd, ho⟩
    have hother : ∀ j, j ≠ i → (D.sectionAt j).val (d 0) ≠ 0 := by
      simpa only [hd0] using hn
    have hh := (D.transverse_iff i hd).mp ⟨ho, hother⟩
    constructor
    · simpa only [hd0] using hh.1
    · simpa only [hd0] using hh.2.mem_regularLocus
  · rintro ⟨hxi, hxR⟩
    obtain ⟨d, hd0, hd⟩ := mem_regularLocus_iff_exists_transverseArc.mp hxR
    have hh := (D.transverse_iff i hd.1).mpr ⟨by simpa [hd0] using hxi, hd⟩
    exact ⟨by simpa only [hd0] using hh.2, d, hd0, hd.1, hh.1⟩

theorem connected (i : analyticComponents E Z) :
    IsConnected (transverseLocus D.line D.sectionAt i) := by
  rw [D.transverseLocus_eq i]
  exact connected_of_mem_regularComponents (D.hypersurface.inter_component_mem_regularComponents i.property)

theorem iUnion_transverseLocus :
    (⋃ i, transverseLocus D.line D.sectionAt i) = hypersurfaceRegularLocus E Z := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ((D.transverseLocus_eq i) ▸ hi).2
  · intro hx
    have hxZ : x ∈ Z := hx.1
    have hx' : x ∈ ⋃ S ∈ analyticComponents E Z, S :=
      D.hypersurface.iUnion_analyticComponents.symm ▸ hxZ
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx'
    exact mem_iUnion.mpr ⟨⟨S, hS⟩, (D.transverseLocus_eq ⟨S, hS⟩).symm ▸ ⟨hxS, hx⟩⟩

theorem dense : closure (⋃ i, transverseLocus D.line D.sectionAt i) = Z := by
  rw [D.iUnion_transverseLocus]
  exact D.hypersurface.closure_regularLocus

end ComponentSections

end ComplexGeometry
