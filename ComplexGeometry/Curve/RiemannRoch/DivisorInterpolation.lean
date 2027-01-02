module

import ComplexGeometry.Fibration.DirectImage.Frame.DirectSectionGerm
import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.Sheaf.Constant.Holomorphic.LiftDiscreteQuotient
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Interpolation of section germs along a divisor of finite support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms
namespace LineCocycle

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T1Space X] {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (K : LineCocycle E X κ)

/-- Lift arbitrary section germs modulo the local defining section,
using vanishing for the kernel line. -/
theorem exists_section_mod_sectionGerm (hd : Dense {x | s.val x ≠ 0})
    (hf : {x | s.val x = 0}.Finite) (hz : Subsingleton ((L.homLine K).cohomology 1))
    (u : ∀ x : X, holomorphicGerms E x) :
    ∃ t : K.sections, ∀ x, sectionGerm s x ∣ sectionGerm t x - u x := by
  have hh : HasDiscreteStalkSupport (divisorModule s K) :=
    hasDiscreteStalkSupport_of_finite hf fun _ hx ↦
      (isDivisorLine_divisorModule K s).subsingleton hx
  obtain ⟨v,hv⟩ := exists_cohomologyZero_of_discrete_quotient
    (shortExact_divisorSequence K hd) hh hz (fun x ↦ divisorGerm s K x (u x))
  obtain ⟨t,ht⟩ := K.sectionsTopEquiv.surjective (moduleCohomologyZero K.moduleSheaf v)
  refine ⟨t,fun x ↦ ?_⟩
  rw [← divisorGerm_eq_zero_iff s K x, map_sub, sub_eq_zero]
  rw [← K.stalkEquiv_global t x,ht]
  change moduleStalkMap x (divisorProjection s K)
    ((K.stalkEquiv x).symm (K.stalkEquiv x _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact hv x

end LineCocycle

end ComplexGeometry
