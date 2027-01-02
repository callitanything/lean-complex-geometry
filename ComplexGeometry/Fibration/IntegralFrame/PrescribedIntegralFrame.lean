module

import ComplexGeometry.Fibration.IntegralFrame.IntegralFrameLift
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Sheaf.Period.Gluing.IntegralProductValue

/-!
# Completing a section with a prescribed complementary value
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  {p : C(X, B)} {hp : IsProperMap p} {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [LocallyCompactSpace X] [SecondCountableTopology X] [StronglyLocallyContractibleSpace X]
  (h : HasProductBasis p U) {s : integralFirstSections p U}

include h

theorem exists_integralFrame_of_basis_at (b : U) {d : fiberCohomology p b.val ℤ}
    (hd : IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d) :
    ∃ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V),
      IsIntegralFrame p hp (integralFirstRestrict p e s) t ∧
        integralFirstValue p hp b.val hb t = d := by
  obtain ⟨V, e, hbV, hV⟩ := exists_bijective_integralFirstValue p hp h b.val b.property
  obtain ⟨t, ht⟩ := (hV ⟨b.val, hbV⟩).surjective d
  refine ⟨V, e, hbV, t, ?_, ht⟩
  apply isIntegralFrame_of_bijective p hp hV ⟨b.val, hbV⟩
  rw [integralFirstValue_restrict, ht]
  exact hd

end ComplexGeometry
