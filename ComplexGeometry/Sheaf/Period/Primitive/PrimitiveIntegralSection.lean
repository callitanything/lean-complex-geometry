module

import ComplexGeometry.Fibration.IntegralFrame.IntegralMultiplicity
import ComplexGeometry.Sheaf.Period.Gluing.IntegralGluing
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Algebra.IntersectionMatrix.PositiveMultiple
import ComplexGeometry.Sheaf.Period.Primitive.LocalPrimitiveSection
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveValue

/-!
# Dividing a nowhere vanishing integral section by its constant multiplicity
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

theorem exists_primitive_integral_section [ConnectedSpace ↥U] :
    ∃ (n : ℕ) (_ : 0 < n) (s : integralFirstSections p U),
      n • s = z ∧ IsPrimitiveIntegralSection p hp s := by
  classical
  obtain ⟨n, hn, hvals⟩ := exists_constant_integral_multiplicity p hp h z hG hz
  let Q (b : U) (x : fiberCohomology p b.val ℤ) : Prop :=
    (∃ y, IsIntegerBasisPair x y) ∧
      n • x = integralFirstValue p hp b.val b.property z
  have hu : ∀ b x y, Q b x → Q b y → x = y := by
    intro b x y hx hy
    obtain ⟨dx, hdx⟩ := hx.1
    obtain ⟨dy, hdy⟩ := hy.1
    exact (hdx.eq_of_positive_multiple hdy hn (hx.2.trans hy.2.symm)).2
  have hl : ∀ b : U, ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ s : integralFirstSections p V, ∀ a : V,
        Q ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property s) := by
    intro b
    obtain ⟨V, e, hb, m, hm, s, t, he, hf⟩ :=
      exists_local_primitive_section p hp h z hG hz b
    refine ⟨V, e, hb, s, ?_⟩
    intro a
    obtain ⟨x, y, hxy, hx⟩ := hvals ⟨a.val, e a.property⟩
    have hmn : m = n := (hf.positive_multiple_eq p hp hm he a hxy (by
      simpa only [integralFirstValue_restrict] using hx)).1
    refine ⟨⟨_, hf a⟩, ?_⟩
    rw [← hmn, ← map_nsmul, he, integralFirstValue_restrict]
  obtain ⟨s, hs, -⟩ := existsUnique_integralFirstSection_of_local p hp Q hu hl
  refine ⟨n, hn, s, ?_, ?_⟩
  · apply integralFirstValue_ext p hp
    intro b hb
    simpa only [map_nsmul] using (hs ⟨b, hb⟩).2
  · intro b
    exact (hs b).1

end ComplexGeometry
