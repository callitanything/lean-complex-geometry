module

import ComplexGeometry.Fibration.DirectImage.Frame.DirectSectionGerm
import ComplexGeometry.Sheaf.Constant.Holomorphic.LiftDiscreteQuotient
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Reduced.ReducedRestrictionExact
import ComplexGeometry.Sheaf.Stalk.StalkExact
import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveCohomology
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Prescribing the normalization defect of a global section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

namespace IsCurveNormalization

open CategoryTheory Limits

variable (hz : Subsingleton (moduleCohomology (divisorModule s K) 1))

include d h hr hz

/-- Prescribe the germs at every branch up to the restriction of one ambient
germ at each point of the image. -/
theorem exists_section_mod_fiberPullback
    (u : ∀ x : X, ∀ y : ↥(i ⁻¹' {x}), holomorphicGerms ℂ y.val) :
    ∃ t : (K.pullback h.holomorphic).sections, ∀ x, ∃ a : holomorphicGerms E x,
      ∀ y : ↥(i ⁻¹' {x}), sectionGerm t y.val - u x y = fiberPullback h.holomorphic x a y := by
  have ha := hr.isAnalyticHypersurface
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  have he := hr'.shortExact_pullbackSequence h.holomorphic K h.proper.isClosedMap h.finite
  let q := cokernel.π (K.pullbackUnit h.holomorphic)
  let e := fun x ↦ K.directStalkCoeffEquiv h.holomorphic h.proper.isClosedMap (h.finite x)
  have hs : HasDiscreteStalkSupport (K.pullbackQuotient h.holomorphic) := by
    apply hasDiscreteStalkSupport_of_finite (h.finite_singular_of_compact_source d ha)
    intro x hx
    let r := K.pullbackQuotientStalkEquiv h.holomorphic h.proper.isClosedMap (h.finite x)
    exact r.toEquiv.subsingleton_congr.mpr (h.subsingleton_defect_of_regular d ha hx)
  obtain ⟨v,hv⟩ := exists_cohomologyZero_of_discrete_quotient he hs hz
    (fun x ↦ moduleStalkMap x q ((e x).symm (u x)))
  obtain ⟨t,ht⟩ := K.exists_section_of_direct_image h.holomorphic h.proper.isClosedMap h.finite v
  refine ⟨t,fun x ↦ ?_⟩
  have hk : moduleStalkMap x q (cohomologyZeroGerm
      ((holomorphicPushforward h.holomorphic).obj (K.pullback h.holomorphic).moduleSheaf) x v -
      (e x).symm (u x)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hv x
  obtain ⟨w,hw⟩ := (exact_cokernel_moduleStalkMap x (K.pullbackUnit h.holomorphic) _).mp hk
  refine ⟨K.stalkEquiv x w,fun y ↦ ?_⟩
  have hu := (K.directStalkCoeffEquiv_pullbackUnit h.holomorphic h.proper.isClosedMap
    (h.finite x) w).symm.trans (congrArg (e x) hw)
  rw [map_sub,LinearEquiv.apply_symm_apply] at hu
  rw [hu,Pi.sub_apply]
  exact congrArg (· - u x y) (ht x y).symm

end IsCurveNormalization

end ComplexGeometry
