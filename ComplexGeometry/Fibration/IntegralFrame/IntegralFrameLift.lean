module

public import ComplexGeometry.Fibration.IntegralFrame.Basic
import ComplexGeometry.Sheaf.Period.Gluing.IntegralProductValue
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# Completing a primitive class on a neighborhood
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
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem isIntegralFrame_of_bijective {s t : integralFirstSections p U}
    (h : ∀ a : U, Function.Bijective (integralFirstValue p hp a.val a.property))
    (b : U) (hb : IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) (integralFirstValue p hp b.val b.property t)) :
    IsIntegralFrame p hp s t := by
  intro a
  exact (IsIntegerBasisPair.map_iff (integralFirstValue p hp a.val a.property) (h a)).mpr
    ((IsIntegerBasisPair.map_iff (integralFirstValue p hp b.val b.property) (h b)).mp hb)

variable [LocallyCompactSpace X] [SecondCountableTopology X] [StronglyLocallyContractibleSpace X]

theorem IsPrimitiveIntegralSection.exists_frame_near (h : HasProductBasis p U)
    {s : integralFirstSections p U} (hs : IsPrimitiveIntegralSection p hp s) (b : U) :
    ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ t : integralFirstSections p V, IsIntegralFrame p hp (integralFirstRestrict p e s) t := by
  obtain ⟨V, e, hbV, hV⟩ := exists_bijective_integralFirstValue p hp h b.val b.property
  obtain ⟨y, hy⟩ := hs b
  obtain ⟨t, ht⟩ := (hV ⟨b.val, hbV⟩).surjective y
  refine ⟨V, e, hbV, t, ?_⟩
  apply isIntegralFrame_of_bijective p hp hV ⟨b.val, hbV⟩
  rw [integralFirstValue_restrict, ht]
  exact hy

end ComplexGeometry
