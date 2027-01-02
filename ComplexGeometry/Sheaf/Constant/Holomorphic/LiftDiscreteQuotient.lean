module

import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Prescribing the stalks of a quotient with discrete support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (hS : S.ShortExact)

include hS in
theorem exists_cohomologyZero_of_discrete_quotient (hd : HasDiscreteStalkSupport S.X₃)
    (hv : Subsingleton (moduleCohomology S.X₁ 1)) (u : ∀ x, moduleStalk S.X₃ x) :
    ∃ v : moduleCohomology S.X₂ 0,
      ∀ x, moduleStalkMap x S.g (cohomologyZeroGerm S.X₂ x v) = u x := by
  obtain ⟨s,hs⟩ := hd.exists_section u
  let t := (moduleCohomologyZero S.X₃).symm s
  obtain ⟨v,hv'⟩ := (moduleCohomologyMap_exact_δ hS 0 t).mp (hv.elim _ _)
  refine ⟨v,fun x ↦ ?_⟩
  rw [← cohomologyZeroGerm_naturality,hv']
  change moduleGerm S.X₃ _ (moduleCohomologyZero S.X₃ ((moduleCohomologyZero S.X₃).symm s)) = _
  rw [AddEquiv.apply_symm_apply,hs]

end ComplexGeometry
