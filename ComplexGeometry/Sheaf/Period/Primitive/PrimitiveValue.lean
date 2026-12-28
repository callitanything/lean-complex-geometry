module

public import ComplexGeometry.Algebra.IntersectionMatrix.PositiveMultiple
public import ComplexGeometry.Fibration.IntegralFrame.Basic

/-!
# Reading the primitive value and the multiplicity from a local frame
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

variable {z : integralFirstSections p U}

theorem IsIntegralFrame.positive_multiple_eq {n m : ℕ} (hn : 0 < n)
    {s t : integralFirstSections p U} (h : IsIntegralFrame p hp s t)
    (he : n • s = z) (b : U) {x y : fibreCohomology p b.val ℤ}
    (hk : IsIntegerBasisPair x y) (hz : m • x = integralFirstValue p hp b.val b.property z) :
    n = m ∧ integralFirstValue p hp b.val b.property s = x := by
  apply (h b).eq_of_positive_multiple hk hn
  calc
    n • integralFirstValue p hp b.val b.property s =
        integralFirstValue p hp b.val b.property (n • s) := by rw [map_nsmul]
    _ = integralFirstValue p hp b.val b.property z := by rw [he]
    _ = m • x := hz.symm

end ComplexGeometry
