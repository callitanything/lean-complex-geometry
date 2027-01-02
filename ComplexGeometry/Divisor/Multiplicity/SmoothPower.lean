module

import ComplexGeometry.Divisor.Multiplicity.SmoothOrder
import ComplexGeometry.AnalyticSet.Smooth.SmoothPieces
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Divisor.Multiplicity.SmoothResidual
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# A divisor supported on a smooth hypersurface is locally a power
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

variable (hs : IsDefiningSection s S)

include hs e in
theorem germ_of_subset (hw : IsDefiningSection w C) (h : C ⊆ S) (hx : x ∈ C) :
    ∃ v : holomorphicGerms E x, IsUnit v ∧ sectionGerm w x = sectionGerm s x * v := by
  obtain ⟨u,rfl⟩ := (hw.dividesSection_iff).mpr fun y hy ↦
    (hs.zero_iff y).mpr (h hy)
  have d : finrank ℂ E = 2 := by rw [e.toLinearEquiv.finrank_eq]; simp [finrank_prod]
  have hm := hs.multiplicityAt (h hx) d
  rw [multiplicityAt_mapSections e, hw.multiplicityAt hx d] at hm
  have hu : (A.homLine L).multiplicityAt u x = 0 :=
    ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) (hm.trans (zero_add _).symm)
  have hv : IsUnit (sectionGerm u x) := by
    rw [holomorphicGerms.isUnit_iff,value_sectionGerm]
    exact (multiplicityAt_eq_zero u x).mp hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨↑(v⁻¹),(v⁻¹).isUnit,?_⟩
  rw [sectionGerm_mapSections,← hv,mul_assoc,Units.mul_inv, mul_one]

include hs e in
theorem exists_power_germ_of_subset (hx : x ∈ S)
    (ht : K.multiplicityAt t x ≠ ⊤) (hz : {y | t.val y = 0} ⊆ S) :
    ∃ v : holomorphicGerms E x, IsUnit v ∧
      sectionGerm t x = sectionGerm s x ^ (K.multiplicityAt t x).toNat * v := by
  obtain ⟨C,hC,hx',hc,hc',he⟩ := (hs.isSmoothHypersurface e.toLinearEquiv).exists_connected_piece hx
  have hw := hc'.isDefiningSection
  obtain ⟨u,hu,hu'⟩ := hw.exists_power_germ e hc hx' ht
    (by filter_upwards [he x hx'] with y hy hy'; exact hy (hz hy'))
  obtain ⟨v,hv,hv'⟩ := hs.germ_of_subset e hw hC hx'
  refine ⟨_,(hv.pow (K.multiplicityAt t x).toNat).mul hu,?_⟩
  rw [hu',hv',mul_pow,mul_assoc]

include hs e in
theorem eventually_multiplicityAt_eq (hx : x ∈ S)
    (ht : K.multiplicityAt t x ≠ ⊤) (hz : {y | t.val y = 0} ⊆ S) :
    ∀ᶠ y in 𝓝 x, y ∈ S → K.multiplicityAt t y = K.multiplicityAt t x := by
  obtain ⟨C,hC,hx',hc,hc',he⟩ := (hs.isSmoothHypersurface e.toLinearEquiv).exists_connected_piece hx
  obtain ⟨n,u,hu,hn,hm⟩ := (hc'.isDefiningSection).exists_factor_along e hc hx' ht
  have ha (y : X) (hy : y ∈ C) : K.multiplicityAt t y = n := (hm y hy).2.mpr (by
    filter_upwards [he y hy] with z hz' h
    exact hz' (hz h))
  filter_upwards [he x hx'] with y hy h
  exact (ha y (hy h)).trans (ha x hx').symm

end IsDefiningSection

end LineCocycle

end ComplexGeometry
