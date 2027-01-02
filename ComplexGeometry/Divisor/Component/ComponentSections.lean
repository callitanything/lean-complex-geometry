module

public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents

/-!
# Reduced sections for all analytic components of a hypersurface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- One reduced section for each analytic component. -/
structure ComponentSections (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) where
  hypersurface : IsAnalyticHypersurface E Z
  line : analyticComponents E Z → LineCocycle E M M
  sectionAt : ∀ i, (line i).sections
  reduced : ∀ i, (line i).IsReducedSection (sectionAt i) i.val

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} (D : ComponentSections E Z)

theorem IsAnalyticHypersurface.nonempty_componentSections (h : IsAnalyticHypersurface E Z) :
    Nonempty (ComponentSections E Z) := by
  classical
  have hex (i : analyticComponents E Z) := (h.component i.property).exists_reduced_section
  choose L s hs using hex
  exact ⟨⟨h, L, s, hs⟩⟩

namespace ComponentSections

theorem notMem_iff (x : M) : x ∉ Z ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := by
  constructor
  · intro hx i hzero
    have hi : x ∈ i.val := ((D.reduced i).eq_zero_iff x).mp hzero
    have hxZ : x ∈ Z := by
      rw [← D.hypersurface.iUnion_analyticComponents]
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    exact hx hxZ
  · intro hn hx
    have hx' : x ∈ ⋃ S ∈ analyticComponents E Z, S := D.hypersurface.iUnion_analyticComponents.symm ▸ hx
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx'
    let i : analyticComponents E Z := ⟨S, hS⟩
    exact hn i (((D.reduced i).eq_zero_iff x).mpr hxS)

theorem transverse_iff (i : analyticComponents E Z) {d : ℂ → M}
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) :
    ((D.line i).orderAlong (D.sectionAt i) d = 1 ∧
      ∀ j, j ≠ i → (D.sectionAt j).val (d 0) ≠ 0) ↔
    d 0 ∈ i.val ∧ IsTransverseArc E Z d := by
  constructor
  · rintro ⟨ho, hn⟩
    have hi := ((D.reduced i).orderAlong_eq_one_iff hd).mp ho
    have hx : d 0 ∈ i.val := hi.mem_regularLocus.1
    refine ⟨hx, (D.hypersurface.transverse_iff_of_mem_component i.property hx).mpr ⟨hi, ?_⟩⟩
    intro T hT hne hmem
    let j : analyticComponents E Z := ⟨T, hT⟩
    have hji : j ≠ i := by
      intro he
      exact hne (congrArg Subtype.val he)
    exact hn j hji (((D.reduced j).eq_zero_iff (d 0)).mpr hmem)
  · rintro ⟨hx, hZ⟩
    obtain ⟨hi, hn⟩ := (D.hypersurface.transverse_iff_of_mem_component i.property hx).mp hZ
    refine ⟨((D.reduced i).orderAlong_eq_one_iff hd).mpr hi, ?_⟩
    intro j hji hz
    have hne : j.val ≠ i.val := fun he ↦ hji (Subtype.ext he)
    exact hn j.val j.property hne (((D.reduced j).eq_zero_iff (d 0)).mp hz)

end ComponentSections

end ComplexGeometry
