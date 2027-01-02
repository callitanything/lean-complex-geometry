module

import ComplexGeometry.Surface.ProjectivePlane.ResolvingPencil
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
public import ComplexGeometry.Surface.ProjectivePlane.Surface
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.ProjectivePlane.Atlas
public import ComplexGeometry.Surface.ProjectivePlane.Compact
public import ComplexGeometry.Surface.ProjectivePlane.Separation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
import ComplexGeometry.Surface.Ruled.Numerical.CharacteristicNumbers

/-!
# Characteristic numbers of the complex projective plane via its ruling after one blowup
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

include e in
/-- The calculation applies directly to a copy of the plane with a different model. -/
theorem characteristic_numbers_of_plane (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    firstBettiNumber X = 0 ∧ bettiNumber X 2 = 1 ∧ structureEulerChar E X = 1 ∧
      canonicalSquare X d = 9 ∧ eulerChar X = 3 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let u := (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [finrank_prod,d])).toContinuousLinearEquiv
  let a := pencilCenter e
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup u a)
  have hr := isRuledSurface_pointBlowup e u
  have hb := PointBlowup.isPointBlowdown u a
  obtain ⟨h₁,h₂⟩ := hb.bettiNumbers
  have h₁' : firstBettiNumber X = 0 := h₁.symm.trans (by simpa using hr.firstBettiNumber_eq)
  have h₂' : bettiNumber X 2 = 1 := by
    apply ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
    change 1 + bettiNumber X 2 = 1 + 1
    rw [add_comm,← h₂]
    exact hr.secondBettiNumber_eq_two.trans (by norm_num)
  obtain ⟨hc,hk,-⟩ := hr.characteristic_numbers
  rw [(IsBlowdownSequence.one hb).structureEulerChar_eq] at hc
  rw [hb.canonicalSquare_eq d] at hk
  refine ⟨h₁',h₂',by simpa using hc,by norm_num at hk; omega,?_⟩
  change eulerChar X = 3
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar d,h₁',h₂']
  norm_num

theorem characteristic_numbers :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,ℂ × ℂ)) ProjectivePlane
    firstBettiNumber ProjectivePlane = 0 ∧ bettiNumber ProjectivePlane 2 = 1 ∧
      structureEulerChar (ℂ × ℂ) ProjectivePlane = 1 ∧
      canonicalSquare ProjectivePlane surface.dimension = 9 ∧ eulerChar ProjectivePlane = 3 :=
  characteristic_numbers_of_plane (Diffeomorph.refl _ _ _) surface.dimension

end ComplexGeometry.ProjectivePlane
