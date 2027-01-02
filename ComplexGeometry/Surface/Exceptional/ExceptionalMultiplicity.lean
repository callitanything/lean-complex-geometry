module

public import ComplexGeometry.Surface.Blowup.Transform.TotalTransform
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Divisor.Multiplicity.MaximalDivision
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The coefficient of the exceptional divisor in a total transform

A transverse arc through a point where the quotient is nonzero realizes
the multiplicity downstairs.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)

abbrev transformLine (L : LineCocycle E X ι) (n : ℕ) :=
  ((exceptionalLine e a).power n).homLine (L.pullback (contMDiff_blowdown e a))

theorem multiplicityAt_eq_of_quotient {n : ℕ}
    (u : ((exceptionalLine e a).power n).Hom (L.pullback (contMDiff_blowdown e a)))
    (hu : u.mapSections ((exceptionalLine e a).powSection (exceptionalSection e a) n) =
      totalTransform e a s) (hv : ∃ x ∈ range (exceptional e a), u.val x ≠ 0) :
    L.multiplicityAt s a = n := by
  refine le_antisymm ?_ (le_multiplicityAt_of_divides e a s ⟨u,hu⟩)
  obtain ⟨x,hx,hv⟩ := hv
  have hD := isDefiningSection_exceptional e a
  have hz := (hD.zero_iff _).mpr hx
  obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_one e.toLinearEquiv hz (hD.transverse x hz)
  have huc : (transformLine e a L n).orderAlong u c = 0 :=
    (orderAlong_eq_zero hc).mpr (by rw [h0]; exact hv)
  have ht := multiplicityAt_le_orderAlong s ((contMDiff_blowdown e a _).comp 0 hc)
  have he : (blowdown e a ∘ c) 0 = a := by
    rw [comp_apply,h0]
    exact (exceptionalSection_zero_iff e a x).mp hz
  rw [he,← orderAlong_pullback (contMDiff_blowdown e a) s c,
    show L.pullbackSections (contMDiff_blowdown e a) s = _ from hu.symm,
    orderAlong_mapSections u _ hc, orderAlong_powSection _ _ hc, ho, mul_one,
    show (((exceptionalLine e a).power n).homLine _).orderAlong u c = 0 from huc,
    zero_add] at ht
  exact ht

theorem exists_quotient (hs : L.multiplicityAt s a ≠ ⊤) :
    ∃ u : ((exceptionalLine e a).power (L.multiplicityAt s a).toNat).Hom
        (L.pullback (contMDiff_blowdown e a)),
      u.mapSections ((exceptionalLine e a).powSection (exceptionalSection e a)
        (L.multiplicityAt s a).toNat) = totalTransform e a s ∧
      ∃ x ∈ range (exceptional e a), u.val x ≠ 0 := by
  obtain ⟨d,h0,hd,ho⟩ := exists_arc_multiplicity e a s
  obtain ⟨n,u,hu,hv⟩ := (isDefiningSection_exceptional e a).exists_quotient_of_finite_order
    hd h0 (ho.trans_ne hs)
  have hn : (L.multiplicityAt s a).toNat = n := by
    rw [multiplicityAt_eq_of_quotient e a s u hu hv,ENat.toNat_natCast]
  rw [hn]
  exact ⟨u,hu,hv⟩

end PointBlowup

end ComplexGeometry
