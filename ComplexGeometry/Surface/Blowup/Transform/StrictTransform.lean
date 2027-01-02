module

public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The strict transform of a divisor presented by a section

The residual section is characterized by the total transform identity.
Finiteness of the point multiplicity is local to the center.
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

/-- The pullback line twisted by the negative exceptional multiplicity. -/
abbrev strictTransformLine := transformLine e a L (L.multiplicityAt s a).toNat

/-- Divide the total transform by the full exceptional factor. -/
def strictTransform : (strictTransformLine e a s).sections :=
  (exists_quotient e a s hs).choose

/-- The decomposition in the original line of the total transform. -/
theorem strictTransform_mul (p : PointBlowup e a) :
    (strictTransform e a s hs).val p * (exceptionalSection e a).val p ^
      (L.multiplicityAt s a).toNat = s.val (blowdown e a p) :=
  congrArg (fun t : (L.pullback (contMDiff_blowdown e a)).sections ↦ t.val p)
    (exists_quotient e a s hs).choose_spec.1

theorem exists_ne_zero_exceptional :
    ∃ b : RiemannSphere, (strictTransform e a s hs).val (exceptional e a b) ≠ 0 := by
  obtain ⟨_,⟨b,rfl⟩,h⟩ := (exists_quotient e a s hs).choose_spec.2
  exact ⟨b,h⟩

theorem strictTransform_eq_zero_iff {p : PointBlowup e a} (hp : blowdown e a p ≠ a) :
    (strictTransform e a s hs).val p = 0 ↔ s.val (blowdown e a p) = 0 := by
  rw [← strictTransform_mul e a s hs p,mul_eq_zero,
    or_iff_left (pow_ne_zero _ ((exceptionalSection_zero_iff e a p).not.mpr hp))]

theorem strictTransform_ne_zero : strictTransform e a s hs ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_ne_zero_exceptional e a s hs
  exact fun h ↦ hb (congrArg (fun t : (strictTransformLine e a s).sections ↦
    t.val (exceptional e a b)) h)

theorem strictTransform_unique (t : (strictTransformLine e a s).sections)
    (ht : ∀ p, t.val p * (exceptionalSection e a).val p ^
      (L.multiplicityAt s a).toNat = s.val (blowdown e a p)) :
    t = strictTransform e a s hs := by
  apply eq_of_dense (isDefiningSection_exceptional e a).dense_ne_zero
  intro p hp
  exact mul_right_cancel₀ (pow_ne_zero _ hp)
    ((ht p).trans (strictTransform_mul e a s hs p).symm)

end PointBlowup

end ComplexGeometry
