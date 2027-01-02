module

import ComplexGeometry.Sheaf.Period.Primitive.LocalPrimitiveSection
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveValue
public import Mathlib.Topology.LocallyConstant.Basic
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Algebra.AbelianGroup.PrimitiveGenerator

/-!
# The positive integral multiplicity is constant on a connected open
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B} (h : HasProductBasis p U)

attribute [local instance] push_leftExact push_additive enough has_ext

include h

variable (z : integralFirstSections p U)
  (hG : ∀ b : U, Nonempty (fiberCohomology p b.val ℤ ≃+ (ℤ × ℤ)))
  (hz : ∀ b : U, integralFirstValue p hp b.val b.property z ≠ 0)

include hG hz

theorem exists_constant_integral_multiplicity [ConnectedSpace ↥U] :
    ∃ (n : ℕ) (_ : 0 < n), ∀ b : U,
    ∃ x y : fiberCohomology p b.val ℤ,
      IsIntegerBasisPair x y ∧ n • x = integralFirstValue p hp b.val b.property z := by
  classical
  choose n hn a d ha had using fun b : U ↦
    exists_integerBasisPair_of_ne_zero (Classical.choice (hG b)) (hz b)
  have hnloc : IsLocallyConstant n := (IsLocallyConstant.iff_eventually_eq n).mpr (by
    intro u
    obtain ⟨V, e, hu, m, hm, s, t, he, hf⟩ :=
      exists_local_primitive_section p hp h z hG hz u
    have hconst (v : U) (hv : v.val ∈ V) : m = n v := by
      apply (hf.positive_multiple_eq p hp hm he ⟨v.val, hv⟩ (had v) ?_).1
      simpa only [integralFirstValue_restrict] using ha v
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hu] with v hv
    exact (hconst v hv).symm.trans (hconst u hu))
  let u : U := Classical.choice inferInstance
  refine ⟨n u, hn u, ?_⟩
  intro b
  refine ⟨a b, d b, had b, ?_⟩
  rw [hnloc.apply_eq_of_preconnectedSpace u b]
  exact ha b

end ComplexGeometry
