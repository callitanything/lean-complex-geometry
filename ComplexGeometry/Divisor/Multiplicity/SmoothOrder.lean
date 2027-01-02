module

import ComplexGeometry.Divisor.Multiplicity.SmoothResidual
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import ComplexGeometry.Curve.Germ.ProductOrders
import ComplexGeometry.Divisor.Multiplicity.MaximalDivision
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The order along an embedded curve and the pointwise multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E X : Type} {ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {C S : Set X} {x : X}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {A : LineCocycle E X ν}
  {s : L.sections} {t : K.sections} {w : A.sections} (e : E ≃L[ℂ] ℂ × ℂ)

namespace IsDefiningSection

variable (hs : IsDefiningSection s C) {n : ℕ} {u : (L.power n).Hom K}

include hs e in
theorem multiplicityAt_factor (hx : x ∈ C) (hu : u.mapSections (L.powSection s n) = t) :
    K.multiplicityAt t x = ((L.power n).homLine K).multiplicityAt u x + n := by
  rw [← hu, multiplicityAt_mapSections e, multiplicityAt_powSection,
    hs.multiplicityAt hx (by rw [e.toLinearEquiv.finrank_eq]; simp [finrank_prod]),mul_one]

include hs e in
theorem exists_factor_along (hc : IsConnected C) (hx : x ∈ C)
    (ht : K.multiplicityAt t x ≠ ⊤) :
    ∃ (n : ℕ) (u : (L.power n).Hom K), u.mapSections (L.powSection s n) = t ∧
      (∃ z ∈ C, u.val z ≠ 0) ∧ ∀ y ∈ C, (n : ℕ∞) ≤ K.multiplicityAt t y ∧
        (K.multiplicityAt t y = n ↔ ∀ᶠ w in 𝓝 y, t.val w = 0 → w ∈ C) := by
  obtain ⟨c,rfl,hc',he⟩ := exists_orderAlong_eq_multiplicityAt t x
  obtain ⟨m,v,hv,hn⟩ := hs.exists_quotient_of_finite_order hc' hx
    (he.symm ▸ ht : K.orderAlong t c ≠ ⊤)
  refine ⟨m,v,hv,hn,?_⟩
  intro y hy
  rw [hs.multiplicityAt_factor e hy hv,← hs.residual_ne_zero_iff e hc hy hv hn,
    ← multiplicityAt_eq_zero]
  refine ⟨le_add_self,?_⟩
  exact ⟨fun h ↦ ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top m) (h.trans (zero_add _).symm),
    fun h ↦ by rw [h,zero_add]⟩

include hs e in
theorem exists_power_germ (hc : IsConnected C) (hx : x ∈ C)
    (ht : K.multiplicityAt t x ≠ ⊤) (hz : ∀ᶠ y in 𝓝 x, t.val y = 0 → y ∈ C) :
    ∃ v : holomorphicGerms E x, IsUnit v ∧
      sectionGerm t x = sectionGerm s x ^ (K.multiplicityAt t x).toNat * v := by
  obtain ⟨m,v,hv,hn,hm⟩ := hs.exists_factor_along e hc hx ht
  refine ⟨sectionGerm v x,?_,?_⟩
  · rw [holomorphicGerms.isUnit_iff,value_sectionGerm]
    exact (hs.residual_ne_zero_iff e hc hx hv hn).mpr hz
  · rw [(hm x hx).2.mpr hz, ENat.toNat_natCast,← hv,sectionGerm_mapSections,sectionGerm_powSection]

end IsDefiningSection

end LineCocycle

end ComplexGeometry
