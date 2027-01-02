module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorAmbientPullback
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Effective restrictions, component degrees, and intersection with the support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  (ha : ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0)

include D in
omit [T2Space X] in
/-- Sections cutting a second irreducible curve not contained in the
first support are nonzero on every component. -/
theorem no_common_component_of_irreducible (hr : K.IsReducedSection a S)
    (hi : IsIrreducibleAnalyticSubset E S) (h : ¬ S ⊆ {x | s.val x = 0}) :
    ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0 := by
  intro U
  by_contra! hn
  have hu : U.val ⊆ S := fun _ hx ↦ (hr.eq_zero_iff _).mp (hn _ hx)
  have hU := hr.isAnalyticHypersurface.mem_components_of_irreducible (D.component U)
    U.property.1.1 hu
  exact h ((hU.2 ⟨hi,Subset.rfl⟩ hu).trans U.property.1.2)

include ha

theorem pullback_component_ne_zero :
    K.pullbackSections (D.normalization C d).holomorphic a ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := ha C
  obtain ⟨y,rfl⟩ := (D.normalization C d).isNormalization.exists_point hx
  exact fun he ↦ hn (congrFun (congrArg Subtype.val he) y)

include D C d in
theorem projection_ne_zero :
    moduleCohomologyMap 0 (divisorProjection s K) (K.cohomologyZero.symm a) ≠ 0 := by
  let F := (isDivisorLine_divisorModule K s).frames
  let Y := D.normalization C d
  have hz (y : Y.Source) := component_zero C (Y.mem y)
  intro he
  have hh := F.ambientIso_sections Y.holomorphic hz (K.cohomologyZero.symm a)
  rw [LinearEquiv.apply_symm_apply,he,map_zero] at hh
  have hi := Hom.mapSections_injective
    (a := (F.ambientIso Y.holomorphic hz).hom) (fun h ↦ by
      obtain ⟨y⟩ := (inferInstance : Nonempty Y.Source)
      exact (F.ambientIso Y.holomorphic hz).ne_zero y (congrFun (congrArg Subtype.val h) y))
  exact D.pullback_component_ne_zero C d ha (hi (hh.trans (map_zero _).symm))

theorem nonneg_multidegree_of_section :
    0 ≤ D.multidegree d (isDivisorLine_divisorModule K s) C := by
  rw [D.multidegree_divisorModule]
  exact nonneg_degree_of_section (D.pullback_component_ne_zero C d ha)

theorem pos_multidegree_iff :
    0 < D.multidegree d (isDivisorLine_divisorModule K s) C ↔
      ∃ x ∈ C.val, a.val x = 0 := by
  rw [D.multidegree_divisorModule]
  let Y := D.normalization C d
  constructor
  · intro h
    by_contra! hn
    have ht : (K.pullback Y.holomorphic).IsTrivial :=
      ⟨K.pullbackSections Y.holomorphic a,fun y ↦ hn _ (Y.mem y)⟩
    exact h.ne ht.degree_eq_zero.symm
  rintro ⟨x,hx,hz⟩
  obtain ⟨y,rfl⟩ := Y.isNormalization.exists_point hx
  exact lt_of_not_ge fun h ↦ nowhere_zero_of_degree_nonpos (D.pullback_component_ne_zero C d ha) h y hz

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
