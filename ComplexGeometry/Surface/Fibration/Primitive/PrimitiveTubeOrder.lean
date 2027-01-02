module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveRootOrder
import ComplexGeometry.LineBundle.Section.OnSubset.Open
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Curve.Chart.SingleParameter
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Residue.Evaluation.TubeComponents

/-!
# Order of the primitive line on a neighborhood of the full fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

include hpr hc

theorem multiplicity_dvd_orderOf_restrict {W : Opens X} (hw : p ⁻¹' {b} ⊆ W) :
    D.multiplicity ∣ orderOf (D.primitiveLine.restrict W).picardClass := by
  let K := D.primitiveLine.restrict W
  let k := orderOf K.picardClass
  have ht : ((D.primitiveLine.power k).restrict W).IsTrivial :=
    (K.isTrivial_natPower_iff k).mpr (dvd_refl _)
  obtain ⟨w,h,hne⟩ := exists_isSectionAlong_of_isTrivial hw ht
  obtain ⟨x,hx⟩ := (hc b).nonempty
  exact D.multiplicity_dvd_of_isSectionAlong hp b hpr hc h ⟨x,hx,hne x hx⟩

theorem orderOf_primitiveLine_restrict_eq_mul {W : Opens X} (hw : p ⁻¹' {b} ⊆ W) :
    orderOf (D.primitiveLine.restrict W).picardClass =
      D.multiplicity * orderOf (((line (point b)).pullback hp).restrict W).picardClass := by
  obtain ⟨e,-⟩ := D.exists_iso_primitive_pow
  let j : (((line (point b)).pullback hp).restrict W).Iso
      ((D.primitiveLine.restrict W).power D.multiplicity) :=
    e.pullback (contMDiff_subtypeVal (U := W))
  have hn := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  have hd := D.multiplicity_dvd_orderOf_restrict hp b hpr hc hw
  rw [j.picardClass_eq,picardClass_power,zpow_natCast,orderOf_pow_of_dvd hn.ne' hd,
    Nat.mul_div_cancel' hd]

theorem orderOf_primitiveLine_eq_mul :
    orderOf D.primitiveLine.picardClass =
      D.multiplicity * orderOf ((line (point b)).pullback hp).picardClass := by
  obtain ⟨e,-⟩ := D.exists_iso_primitive_pow
  have hn := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  have hd : D.multiplicity ∣ orderOf D.primitiveLine.picardClass := by
    obtain ⟨v,hv⟩ := (D.primitiveLine.isTrivial_natPower_iff _).mpr (dvd_refl _)
    obtain ⟨x,hx⟩ := (hc b).nonempty
    exact D.multiplicity_dvd_of_isSectionAlong hp b hpr hc (isSectionAlong_val v _)
      ⟨x,hx,hv x⟩
  rw [e.picardClass_eq,picardClass_power,zpow_natCast,orderOf_pow_of_dvd hn.ne' hd,
    Nat.mul_div_cancel' hd]

theorem orderOf_primitiveLine_tube {U : Opens B}
    (hb : b ∈ U) (hU : U ≤ CurveDivisor.domain (point b) b) :
    orderOf (D.primitiveLine.restrict (fiberTube hp.continuous U)).picardClass =
      D.multiplicity := by
  have hw : p ⁻¹' {b} ⊆ fiberTube hp.continuous U := fun x hx ↦
    show p x ∈ U from (show p x = b from hx).symm ▸ hb
  obtain ⟨t,-,ht⟩ := exists_singleParameter_on hb (fun _ hz ↦ (hU hz).1)
  obtain ⟨e,-⟩ := D.exists_primitiveParameterIso hp b hU ht
  exact Nat.dvd_antisymm ((LineCocycle.isTrivial_natPower_iff _ _).mp
    ((LineCocycle.isTrivial_iff_iso _).mpr ⟨e⟩))
    (D.multiplicity_dvd_orderOf_restrict hp b hpr hc hw)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
