module

import ComplexGeometry.LineBundle.Meromorphic.EffectivePower
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Curve.Point.Powers

/-!
# Excluding distinct effective classes that differ by torsion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν}
  (ha : algebraicDimension E X = 0) (ht : L.IsTorsion) (hn : ¬ L.IsTrivial)

include ha ht hn

/-- If the difference of two effective lines is torsion, it is trivial.
Here only the second line has a section specified in advance. -/
theorem subsingleton_of_torsion_difference {u : B.sections} (hu : u ≠ 0)
    (he : A.picardClass * L.picardClass = B.picardClass) : Subsingleton A.sections := by
  obtain ⟨m,hm,v,hv⟩ := ht
  have hv' : v ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact fun h ↦ hv x (congrFun (congrArg Subtype.val h) x)
  apply not_nontrivial_iff_subsingleton.mp
  intro h
  obtain ⟨t,hne⟩ := exists_ne (0 : A.sections)
  obtain ⟨s,hs⟩ := exists_section_of_effective_power_difference ha hne hu he hm hv'
  exact hn ⟨s,IsTorsion.nowhere_zero (L := L) ⟨m,hm,v,hv⟩ hs⟩

theorem subsingleton_hom_of_torsion {u : B.sections} (hu : u ≠ 0) :
    Subsingleton (L.Hom B) := by
  apply subsingleton_of_torsion_difference ha ht hn (A := L.homLine B) hu
  rw [homLine,picardClass_tensor,picardClass_dual]
  simp [mul_comm]

theorem subsingleton_hom_from_twist_of_torsion {t : A.sections} {u : B.sections}
    (ht' : t ≠ 0) (hu : u ≠ 0) : Subsingleton ((A.homLine L).Hom B) := by
  apply subsingleton_of_torsion_difference ha ht hn (A := (A.homLine L).homLine B)
    (tensorSections_ne_zero ht' hu)
  simp only [homLine,picardClass_tensor,picardClass_dual]
  simp [mul_comm,mul_assoc]

end ComplexGeometry.LineCocycle
