module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Algebra.AbelianGroup.SecondGenerator
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair

/-!
# A pair of integral sections giving bases on the fibers
-/

@[expose] public noncomputable section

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

/-- An integral frame in degree one specified by its value on every fiber. -/
def IsIntegralFrame (s t : integralFirstSections p U) : Prop :=
  ∀ b : U, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) (integralFirstValue p hp b.val b.property t)

/-- A section admitting a completion to a basis in each fiber. -/
def IsPrimitiveIntegralSection (s : integralFirstSections p U) : Prop :=
  ∀ b : U, ∃ y, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) y

theorem IsIntegralFrame.restrict {s t : integralFirstSections p U}
    (h : IsIntegralFrame p hp s t) (e : V ≤ U) :
    IsIntegralFrame p hp (integralFirstRestrict p e s) (integralFirstRestrict p e t) := by
  intro b
  simpa only [integralFirstValue_restrict] using h ⟨b.val, e b.property⟩

theorem IsIntegralFrame.add_left_multiple {s t : integralFirstSections p U}
    (h : IsIntegralFrame p hp s t) (k : ℤ) :
    IsIntegralFrame p hp s (k • s + t) := by
  intro b
  simpa only [map_add, map_zsmul] using (h b).add_left_multiple k

theorem IsIntegralFrame.neg_right {s t : integralFirstSections p U}
    (h : IsIntegralFrame p hp s t) :
    IsIntegralFrame p hp s (-t) := by
  intro b
  simpa only [map_neg] using (h b).neg_right

end ComplexGeometry
