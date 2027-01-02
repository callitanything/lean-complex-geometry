module

import ComplexGeometry.Surface.Normalization.SmoothNormalization
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Section.Differential.Normal
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# The canonical line restricted to a smooth elliptic curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}

omit [ConnectedSpace X] [CompactSpace X] [T2Space X] in
theorem IsReducedSection.canonical_restriction_of_genus_one (d : finrank ℂ E = 2)
    (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
    (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S) :
    ((canonicalLine E X).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass⁻¹ := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hd := hr.isDefiningSection d hs
  have hz : ∀ y, s.val (Y.map y) = 0 := fun y ↦ (hd.zero_iff _).mpr (Y.isNormalization.mem y)
  let u := adjunctionOfSection s Y.holomorphic hz e
    (fun y ↦ Y.isNormalization.immersion y (hs.slice _ (Y.isNormalization.mem y)))
    (fun y ↦ hd.transverse _ (hz y))
  have he := u.picardClass_eq.trans ((picardClass_eq_one_iff _).mpr
    ((isTrivial_canonicalLine_iff_genus_eq_one Y.Source).mpr hg))
  rw [pullback_tensor, picardClass_tensor] at he
  exact eq_inv_of_mul_eq_one_left he

end ComplexGeometry.LineCocycle
