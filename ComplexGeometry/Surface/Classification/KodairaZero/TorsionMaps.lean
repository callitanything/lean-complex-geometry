module

import ComplexGeometry.LineBundle.Section.RigidPower
import ComplexGeometry.Surface.Classification.KodairaZero.AdjointBound
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Curve.Point.Powers
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Torsion lines have no maps to the two effective targets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hk : kodairaDimension E X ≤ 0)
  {v : (canonicalLine E X).sections} (hv : v ≠ 0)

include hs hu hd hk hv

/-- A torsion line has no nonzero map to either the canonical line
or the adjoint by the chosen subdivisor, unless it is trivial. -/
theorem LineCocycle.DividesSection.subsingleton_torsion_maps
    {κ : Type*} {A : LineCocycle E X κ} (ht : A.IsTorsion) (ha : ¬ A.IsTrivial) :
    Subsingleton (A.Hom (canonicalLine E X)) ∧
      Subsingleton ((F.homLine A).Hom (canonicalLine E X)) := by
  obtain ⟨n,hn,hpow⟩ := ht
  let K := canonicalLine E X
  have hb : finrank ℂ (K.power n).sections ≤ 1 := by
    rw [show K = canonicalLine E X from rfl,canonicalLine_sections]
    exact (kodairaDimension_le_zero_iff E X).mp hk n hn
  constructor
  · apply subsingleton_of_torsion_difference_of_power_bound hn hpow ha hv hb
      (A := A.homLine K)
    rw [homLine,picardClass_tensor,picardClass_dual]
    simp [K,mul_comm]
  apply subsingleton_of_torsion_difference_of_power_bound hn hpow ha
    (tensorSections_ne_zero hv hs) (hd.finrank_adjoint_power_le_one hs hu hk hn)
    (A := (F.homLine A).homLine K)
  simp only [K,homLine,picardClass_tensor,picardClass_dual]
  rw [mul_inv_rev,inv_inv]
  rw [← inv_mul_cancel_left A.picardClass ((canonicalLine E X).picardClass * F.picardClass)]
  ac_rfl

end ComplexGeometry
