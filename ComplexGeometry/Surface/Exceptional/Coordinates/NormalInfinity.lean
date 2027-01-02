module

import ComplexGeometry.Surface.Blowup.PointDirections
public import ComplexGeometry.Analysis.Gluing.Normal.InverseCoefficients
public import ComplexGeometry.Surface.Exceptional.Coordinates.SurfaceNormalArcs
import ComplexGeometry.Analysis.Gluing.Arc.InverseArc

/-!
# Normalization of the derivative in the patch at infinity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Atlas

variable (T : Atlas P) {p q r : ↥T.centers}

def inversePatch (p : ↥T.centers) : Set ℂ := atInfinity.symm ⁻¹' T.patch p

theorem open_inversePatch (p : ↥T.centers) : IsOpen (T.inversePatch p) :=
  (T.isOpen p).preimage (show Continuous atInfinity.symm from
    continuous_iff_continuousAt.mpr fun z ↦ (PointBlowup.contMDiffAt_angle_symm true z).continuousAt)

theorem affine_of_inverse (w : ℂ) (hw : w ∈ T.inversePatch p) (hne : w ≠ 0) :
    w⁻¹ ∈ T.affineCover.U p := by
  change atInfinity.symm w ∈ T.patch p at hw
  rw [atInfinity_symm,reciprocal_coe hne] at hw
  exact hw

theorem center_infinity (hp : infinity ∈ T.patch p) : p.val = infinity := by
  have h := (T.good hp).sphere
  generalize p.val = y at h ⊢
  induction y using OnePoint.rec with
  | infty => rfl
  | coe w => simp [affine] at h

theorem normal_at_inverse (hp : infinity ∈ T.patch p) (v : E) {w : ℂ} (hw : w ≠ 0) :
    normal P p.val (atInfinity.symm w) (w • v) = affineProject P p.val w⁻¹ v := by
  rw [atInfinity_symm,reciprocal_coe hw,affineProject,covector_smul_apply,map_smul,
    T.center_infinity hp]
  simp [transverseScale]

variable {T}

theorem Arcs.first_infinity [CompleteSpace E] (S : T.Arcs) (hp : infinity ∈ T.patch p) :
    normal P p.val infinity (fderiv ℂ (S.sol.inverseValue p 0) 0 1) = 1 := by
  have hz : (0 : ℂ) ∈ T.inversePatch p := by
    simpa [inversePatch,atInfinity_symm] using hp
  let L := fun w ↦ (normal P p.val (atInfinity.symm w)).toLinearMap
  have hn := (T.good hp).reg_normal.continuousAt
  have hc := (PointBlowup.contMDiffAt_angle_symm true 0).continuousAt
  have hL : ContinuousAt (fun w ↦ normal P p.val (atInfinity.symm w)) 0 :=
    hn.comp_of_eq hc (by simp [atInfinity_symm])
  have h := (S.sol.invCoeff_bound (T.open_inversePatch p) T.affine_of_inverse hz 1).1
  have hh : ContinuousAt (fun w ↦ L w (S.sol.invCoeff p w 1)) 0 :=
    hL.clm_apply h.continuousAt
  have ht := S.sol.inverse_normal (T.open_inversePatch p) T.affine_of_inverse hz L hh
    (fun _ _ hw v ↦ T.normal_at_inverse hp v hw)
  simpa [L,atInfinity_symm] using ht

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry
