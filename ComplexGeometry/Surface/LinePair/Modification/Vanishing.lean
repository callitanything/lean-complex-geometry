module

import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor
public import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Component.NegativeRestriction
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.Surface.Blowup.Transform.StrictCoefficient

/-!
# Vanishing under direct and inverse transforms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] in
theorem transfer_empty {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    (hi : L.picardClass = K.picardClass) (h : Subsingleton K.sections) :
    Subsingleton L.sections := by
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp hi
  exact e.sectionsEquivComplex.injective.subsingleton

variable (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  (L : LineCocycle E X ι) (hL : Subsingleton L.sections)
open RiemannSphere
open scoped RiemannSphere

omit [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] in
include hL in
theorem down_empty : Subsingleton (L.pullback (contMDiff_blowdown e a)).sections := by
  let l := ((L.pullback (contMDiff_blowdown e a)).cohomologyZero.symm.trans
    (PointBlowup.cohomologyEquiv e a L 0).symm).trans L.cohomologyZero
  exact l.injective.subsingleton

omit [CompactSpace X] in
theorem minus_empty
    (L : LineCocycle E (PointBlowup e a) ι) (hL : Subsingleton L.sections) :
    Subsingleton ((exceptionalLine e a).homLine L).sections := by
  have hn : exceptionalSection e a ≠ 0 := by
    obtain ⟨p,hp⟩ := (isDefiningSection_exceptional e a).dense_ne_zero.nonempty
    exact fun h ↦ hp (congrArg (fun t : (exceptionalLine e a).sections ↦ t.val p) h)
  let R := (exceptionalLine e a).homLine L
  have : Subsingleton ((exceptionalLine e a).tensor R).sections :=
    transfer_empty (by simp only [R,homLine,picardClass_tensor,picardClass_dual,mul_inv_cancel_left]) hL
  exact (tensorSections_injective R hn).subsingleton

omit [CompactSpace X] [ConnectedSpace X] in
theorem plus_empty
    (L : LineCocycle E (PointBlowup e a) ι) (hL : Subsingleton L.sections)
    (hd : L.degreeOnCurve (contMDiff_exceptional e a) ≤ 0) :
    Subsingleton (L.tensor (exceptionalLine e a)).sections := by
  let R := L.tensor (exceptionalLine e a)
  have hI : Subsingleton ((exceptionalLine e a).homLine R).sections :=
    transfer_empty (by simp only [R,homLine,picardClass_tensor,picardClass_dual];rw [mul_comm L.picardClass,inv_mul_cancel_left]) hL
  have ht : R.degreeOnCurve (contMDiff_exceptional e a) < 0 := by
    unfold R
    rw [degreeOnCurve_tensor,exceptionalLine_degree]
    omega
  have hz (s : R.sections) : s = 0 := by
    obtain ⟨φ,hφ⟩ := (isDefiningSection_exceptional e a).dividesSection_of_degreeOnCurve_neg
      (contMDiff_exceptional e a) s ht
    have hv : φ = 0 := hI.elim _ _
    rw [← hφ,hv]
    apply Subtype.ext
    funext x
    simp [Hom.mapSections_apply]
  exact ⟨fun s t ↦ (hz s).trans (hz t).symm⟩

end ComplexGeometry.SurfaceAnalysis
