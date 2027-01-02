module

import ComplexGeometry.Sheaf.Period.Gluing.IntegralProductValue
public import Mathlib.Topology.LocallyConstant.Basic
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFiber
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# The first integral cohomology groups of the fibers have constant isomorphism type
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

include hp in
theorem nonempty_integralFirstEquiv [PreconnectedSpace ↥U] (a b : U) :
    Nonempty (fiberCohomology p a.val ℤ ≃+ fiberCohomology p b.val ℤ) := by
  classical
  let P (b : U) : Prop := Nonempty (fiberCohomology p a.val ℤ ≃+ fiberCohomology p b.val ℤ)
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).mpr (by
    intro b
    obtain ⟨V, e, hb, hV⟩ := exists_bijective_integralFirstValue p hp h b.val b.property
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hb] with c hc
    let fb := integralFirstValue p hp b.val hb
    let fc := integralFirstValue p hp c.val hc
    let eb := AddEquiv.ofBijective fb (hV ⟨b.val, hb⟩)
    let ec := AddEquiv.ofBijective fc (hV ⟨c.val, hc⟩)
    have hbc : fiberCohomology p b.val ℤ ≃+ fiberCohomology p c.val ℤ := eb.symm.trans ec
    apply propext
    constructor
    · rintro ⟨g⟩
      exact ⟨g.trans hbc.symm⟩
    · rintro ⟨g⟩
      exact ⟨g.trans hbc⟩)
  have ha : P a := ⟨AddEquiv.refl _⟩
  rw [hP.apply_eq_of_preconnectedSpace a b] at ha
  exact ha

end ComplexGeometry
