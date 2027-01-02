module

import ComplexGeometry.Divisor.Reduced.ReducedRestrictionExact
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Curve.Normalization.Defect.FiberQuotient
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.LineBundle.Cohomology.CoherentPullbackQuotient
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
import ComplexGeometry.Sheaf.Coherent.Grauert
import ComplexGeometry.Sheaf.Cohomology.Euler.EulerExact
import ComplexGeometry.Sheaf.Support.FiniteSupport

/-!
# Euler characteristic of a reduced divisor from a finite parametrization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open Module holomorphicGerms

variable [T2Space B]

theorem moduleEulerChar_eq_of_finite (hc : IsClosedMap i) (hf : ∀ y, (i ⁻¹' {y}).Finite)
    (A : SheafOfModules.{0} (holomorphicStructureSheaf F B)) :
    moduleEulerChar A = moduleEulerChar ((holomorphicPushforward hi).obj A) := by
  unfold moduleEulerChar
  congr 1
  funext q
  rw [(finiteDirectImageEquiv hi hc hf A q).finrank_eq]

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (K : LineCocycle E M κ)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
variable [T2Space M] [CompactSpace M] (hp : IsProperMap i) (hf : ∀ y, (i ⁻¹' {y}).Finite)
  {S : Set M} (hS : S.Finite) (ho : ∀ x ∉ S, Subsingleton (fiberQuotient hi x))

include hp hf hS ho

theorem moduleEulerChar_pullbackQuotient :
    moduleEulerChar (K.pullbackQuotient hi) =
      ∑ᶠ y, (finrank ℂ (fiberQuotient hi y) : ℤ) := by
  have := (K.isCoherent_pullbackQuotient hi hp).finiteDimensional_cohomology 0
  let e := fun y ↦ K.pullbackQuotientStalkEquiv hi hp.isClosedMap (hf y)
  have hz : ∀ y ∉ S, Subsingleton (moduleStalk (K.pullbackQuotient hi) y) :=
    fun y hy ↦ (e y).toEquiv.subsingleton_congr.mpr (ho y hy)
  rw [moduleEulerChar_eq_sum_stalk hS hz]
  congr 1
  funext y
  rw [(e y).finrank_eq]

namespace IsReducedSection

variable (hr : L.IsReducedSection s (range i))

include hr

theorem moduleEulerChar_divisorModule_pullback :
    moduleEulerChar (divisorModule s K) = (K.pullback hi).holomorphicEulerChar -
      ∑ᶠ y, (finrank ℂ (fiberQuotient hi y) : ℤ) := by
  let D := hr.pullbackSequence hi K
  have ha : IsCoherent D.X₁ := isCoherent_divisorModule s K
  have hb : IsCoherent D.X₂ := (K.pullback hi).isCoherent_directImage hi hp
  have hc : IsCoherent D.X₃ := K.isCoherent_pullbackQuotient hi hp
  have he := moduleEulerChar_add_of_shortExact (S := D)
    (hr.shortExact_pullbackSequence hi K hp.isClosedMap hf) ha hb hc
  change moduleEulerChar ((holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf) =
    moduleEulerChar (divisorModule s K) + moduleEulerChar (K.pullbackQuotient hi) at he
  rw [← moduleEulerChar_eq_of_finite hi hp.isClosedMap hf,
    K.moduleEulerChar_pullbackQuotient hi hp hf hS ho] at he
  exact eq_sub_of_add_eq he.symm

theorem arithmeticGenus_pullback :
    arithmeticGenus s = 1 - structureEulerChar F B +
      ∑ᶠ y, (finrank ℂ (fiberQuotient hi y) : ℤ) := by
  have he := hr.moduleEulerChar_divisorModule_pullback hi (trivial E M) hp hf hS ho
  change moduleEulerChar (divisorStructureModule s) =
    structureEulerChar F B - ∑ᶠ y, (finrank ℂ (fiberQuotient hi y) : ℤ) at he
  rw [arithmeticGenus,he]
  omega

end IsReducedSection

end LineCocycle

end ComplexGeometry
