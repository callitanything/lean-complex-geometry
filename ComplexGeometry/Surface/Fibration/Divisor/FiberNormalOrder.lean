module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveTubeOrder
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveRootOrder

/-!
# The normal line of the primitive fiber has exact order equal to the multiplicity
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

open CategoryTheory

include hpr hc

/-- Any nonzero effective thickening with the same support gives the same order. -/
theorem trivial_primitivePower_iff {ι : Type*} {L : LineCocycle E X ι}
    {s : L.sections} (hz : ∀ x, s.val x = 0 ↔ p x = b) (k : ℤ) :
    Nonempty (divisorStructureModule s ≅ divisorModule s (D.primitiveLine.power k)) ↔
      (D.multiplicity : ℤ) ∣ k := by
  constructor
  · intro ht
    obtain ⟨w,hw,hne⟩ := exists_isSectionAlong_of_trivial_divisorModule ht
    exact D.multiplicity_dvd_of_frame_along hp b hpr hc
      (hw.mono fun y hy ↦ (hz y).mpr hy) (fun x hx ↦ hne x ((hz x).mpr hx))
  · intro hd
    let U := CurveDivisor.domain (point b) b
    have hb : b ∈ U := CurveDivisor.mem_domain _ b
    let W := fiberTube hp.continuous U
    have hw : ∀ x, s.val x = 0 → x ∈ W := fun x hx ↦
      show p x ∈ U from ((hz x).mp hx).symm ▸ hb
    apply trivial_divisorModule_of_isTrivial_restrict hw
    apply ((D.primitiveLine.restrict W).isTrivial_power_iff k).mpr
    rwa [D.orderOf_primitiveLine_tube hp b hpr hc hb le_rfl]

theorem trivial_normalPower_iff (k : ℤ) :
    Nonempty (divisorStructureModule D.primitiveSection ≅
      divisorModule D.primitiveSection (D.primitiveLine.power k)) ↔ (D.multiplicity : ℤ) ∣ k :=
  D.trivial_primitivePower_iff hp b hpr hc (fun x ↦ (D.primitive_zero_iff x).trans
    (fiberDivisorSection_zero_iff hp b x)) k

theorem trivial_normalLine_iff :
    Nonempty (divisorStructureModule D.primitiveSection ≅
      divisorModule D.primitiveSection D.primitiveLine) ↔ D.multiplicity = 1 := by
  have he := D.trivial_normalPower_iff hp b hpr hc (↑(1 : ℕ))
  rw [Int.natCast_dvd_natCast,Nat.dvd_one,Nat.cast_one,power_one] at he
  exact he

end LineCocycle.IsCompactDivisor

end ComplexGeometry
