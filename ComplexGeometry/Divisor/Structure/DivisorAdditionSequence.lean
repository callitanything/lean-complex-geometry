module

public import ComplexGeometry.Sheaf.Cohomology.CokernelSequence
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# The restriction sequence for a sum of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

namespace LineCocycle

variable {E ι κ μ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (s : L.sections) (t : K.sections) (N : LineCocycle E M μ)

def divisorSumCokernelIso :
    cokernel ((contractSection s (K.homLine N)).moduleMap ≫ (contractSection t N).moduleMap) ≅
      divisorModule (L.tensorSections K s t) N := by
  let i : (L.homLine (K.homLine N)).Iso ((L.tensor K).homLine N) :=
    isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      simp only [homLine,power,tensor,zpow_neg_one,mul_inv,mul_assoc])
  apply cokernel.mapIso _ _ i.moduleIso (CategoryTheory.Iso.refl _)
  rw [CategoryTheory.Iso.refl_hom, Category.comp_id]
  apply moduleMap_ext
  intro U u
  apply Subtype.ext
  funext y
  change (contractSection t N).val y.val *
      ((contractSection s (K.homLine N)).val y.val * u.val y) =
    (contractSection (L.tensorSections K s t) N).val y.val * (i.hom.val y.val * u.val y)
  simp only [contractSection_apply,tensorSections_apply,show i.hom.val y.val = 1 from rfl,one_mul]
  ring

/-- Restrict first to the sum and then to the divisor of the second section. -/
def divisorAdditionSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  replaceMiddle (cokernelCompSequence (contractSection s (K.homLine N)).moduleMap
    (contractSection t N).moduleMap) (divisorSumCokernelIso s t N)

theorem shortExact_divisorAdditionSequence (ht : Dense {x | t.val x ≠ 0}) :
    (divisorAdditionSequence s t N).ShortExact := by
  let := mono_contractSection_of_dense N ht
  exact shortExact_replaceMiddle (shortExact_cokernelCompSequence _ _) _

end LineCocycle

end ComplexGeometry
