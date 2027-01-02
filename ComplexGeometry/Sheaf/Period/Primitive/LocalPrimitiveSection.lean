module

import ComplexGeometry.Algebra.AbelianGroup.PrimitiveGenerator
import ComplexGeometry.Fibration.IntegralFrame.IntegralFrameLift
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Sheaf.Period.Gluing.IntegralProductValue

/-!
# The local primitive part of a nowhere vanishing integral section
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

theorem exists_local_primitive_section (b : U) :
    ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ (n : ℕ) (_ : 0 < n) (s t : integralFirstSections p V),
        n • s = integralFirstRestrict p e z ∧ IsIntegralFrame p hp s t := by
  classical
  obtain ⟨V, e, hb, hV⟩ := exists_bijective_integralFirstValue p hp h b.val b.property
  let a : V := ⟨b.val, hb⟩
  let f := integralFirstValue p hp a.val a.property
  let q : integralFirstSections p V ≃+ (ℤ × ℤ) :=
    (AddEquiv.ofBijective f (hV a)).trans (Classical.choice (hG b))
  have hz' : integralFirstRestrict p e z ≠ 0 := by
    intro he
    have hh := hz b
    apply hh
    rw [← integralFirstValue_restrict p hp e b.val hb z, he, map_zero]
  obtain ⟨n, hn, s, t, he, ht⟩ := exists_integerBasisPair_of_ne_zero q hz'
  refine ⟨V, e, hb, n, hn, s, t, he, ?_⟩
  apply isIntegralFrame_of_bijective p hp hV a
  exact (IsIntegerBasisPair.map_iff f (hV a)).mpr ht

end ComplexGeometry
