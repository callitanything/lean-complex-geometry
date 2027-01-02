module

public import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The multiplicity function decreases under a point blow-up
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
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem multiplicityAt_strictTransform_le (p : PointBlowup e a) :
    (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) p ≤
      L.multiplicityAt s (blowdown e a p) := by
  by_cases h : blowdown e a p = a
  · have he : p ∈ range (exceptional e a) := by rw [range_exceptional]; exact h
    obtain ⟨b,rfl⟩ := he
    exact multiplicityAt_exceptional_le e a s hs b
  · exact (multiplicityAt_strictTransform_of_ne e a s hs h).le

theorem transverse_strictTransform {p : PointBlowup e a}
    (h : L.multiplicityAt s (blowdown e a p) ≤ 1)
    (hp : (strictTransform e a s hs).val p = 0) :
    Surjective (sectionDifferential (strictTransform e a s hs) p) := by
  apply (multiplicityAt_eq_one_iff e.toLinearEquiv hp).mp
  exact le_antisymm ((multiplicityAt_strictTransform_le e a s hs p).trans h)
    (Order.one_le_iff_ne_zero.mpr (fun h0 ↦ (multiplicityAt_eq_zero _ _).mp h0 hp))

omit [T2Space X] in
include e in
theorem multiplicityAt_le_one_of_defining {S : Set X} (hS : IsDefiningSection s S) :
    L.multiplicityAt s a ≤ 1 := by
  by_cases h : s.val a = 0
  · exact ((multiplicityAt_eq_one_iff e.toLinearEquiv h).mpr (hS.transverse a h)).le
  · rw [(multiplicityAt_eq_zero s a).mpr h]
    exact zero_le

theorem isDefiningSection_strictTransform {S : Set X} (hS : IsDefiningSection s S) :
    IsDefiningSection (strictTransform e a s hs) (strictTransformSet e a S) := by
  refine ⟨?_,fun p ↦ transverse_strictTransform e a s hs
    (multiplicityAt_le_one_of_defining e _ s hS)⟩
  have he : {y | s.val y = 0} = S := Set.ext hS.zero_iff
  have h := strictTransform_zeroSet e a s hs
  rw [he] at h
  exact fun p ↦ Set.ext_iff.mp h p

theorem smooth_strictTransform {S : Set X} (hS : IsSmoothHypersurface ℂ E S) :
    IsSmoothHypersurface ℂ E (strictTransformSet e a S) :=
  (isDefiningSection_strictTransform e a _ (lt_of_le_of_lt
      (multiplicityAt_le_one_of_defining e a _ (hS.isDefiningSection))
      (by simp : (1 : ℕ∞) < ⊤)).ne
    (hS.isDefiningSection)).isSmoothHypersurface e.toLinearEquiv

end PointBlowup

end ComplexGeometry
