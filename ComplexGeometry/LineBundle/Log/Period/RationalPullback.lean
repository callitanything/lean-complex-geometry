module

import ComplexGeometry.Curve.Sphere.LineBundle.Continuous
import ComplexGeometry.Curve.Sphere.SimplyConnected
public import ComplexGeometry.LineBundle.Chern.RationalChern
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Chern.Operations
import ComplexGeometry.LineBundle.Continuous.FlatPullback
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Pullback to the projective line when the second Betti number vanishes
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

namespace RiemannSphere

theorem hyperplane_firstChern_zsmul_eq_zero_iff (n : ℤ) :
    n • hyperplane.firstChern = 0 ↔ n = 0 := by
  rw [← LineCocycle.firstChern_power,LineCocycle.firstChern_eq_zero_iff,
    isContinuouslyTrivial_hyperplane_power_iff]

theorem hyperplane_firstChern_injective :
    Injective (fun n : ℤ ↦ n • hyperplane.firstChern) := by
  intro m n hm
  exact sub_eq_zero.mp ((hyperplane_firstChern_zsmul_eq_zero_iff _).mp
    (by rw [sub_smul,sub_eq_zero]; exact hm))

theorem canonical_firstChern :
    (canonicalLine ℂ RiemannSphere).firstChern = (-2 : ℤ) • hyperplane.firstChern := by
  obtain ⟨e⟩ := (LineCocycle.picardClass_eq_iff _ (hyperplane.power (-2))).mp
    (canonical_picardClass.trans (hyperplane.picardClass_power (-2)).symm)
  exact e.firstChern_eq.trans (hyperplane.firstChern_power _)

theorem canonical_firstChern_ne_zero : (canonicalLine ℂ RiemannSphere).firstChern ≠ 0 := by
  rw [canonical_firstChern,Ne,hyperplane_firstChern_zsmul_eq_zero_iff]
  norm_num

theorem canonical_rationalFirstChern_ne_zero :
    (canonicalLine ℂ RiemannSphere).rationalFirstChern ≠ 0 := by
  let := RiemannSphere.simplyConnected
  intro h
  exact canonical_firstChern_ne_zero
    ((canonicalLine ℂ RiemannSphere).firstChern_eq_zero_iff.mpr
      (((canonicalLine ℂ RiemannSphere).rationalFirstChern_eq_zero_iff.mp h).isContinuouslyTrivial))

theorem secondBettiNumber_pos : 0 < bettiNumber RiemannSphere 2 :=
  pos_of_ne_zero fun h ↦ canonical_rationalFirstChern_ne_zero
    ((canonicalLine ℂ RiemannSphere).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h)

end RiemannSphere

open RiemannSphere

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) {f : RiemannSphere → M} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)

theorem firstChern_pullback_sphere_of_rationalFirstChern_eq_zero
    (h : L.rationalFirstChern = 0) : (L.pullback hf).firstChern = 0 := by
  let := RiemannSphere.simplyConnected
  exact (L.pullback hf).firstChern_eq_zero_iff.mpr
    ((L.rationalFirstChern_eq_zero_iff.mp h).isContinuouslyTrivial_pullback hf)

theorem firstChern_pullback_sphere_eq_zero (hb : bettiNumber M 2 = 0) :
    (L.pullback hf).firstChern = 0 :=
  L.firstChern_pullback_sphere_of_rationalFirstChern_eq_zero hf
    (L.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb)

theorem exponent_eq_zero_of_pullback_sphere (hb : bettiNumber M 2 = 0)
    {n : ℤ} (he : (L.pullback hf).picardClass = hyperplane.picardClass ^ n) : n = 0 := by
  obtain ⟨e⟩ := (picardClass_eq_iff _ (hyperplane.power n)).mp
    (he.trans (hyperplane.picardClass_power n).symm)
  rw [← hyperplane_firstChern_zsmul_eq_zero_iff,← firstChern_power,← e.firstChern_eq]
  exact L.firstChern_pullback_sphere_eq_zero hf hb

end LineCocycle

end ComplexGeometry
