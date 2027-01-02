module

import ComplexGeometry.Surface.Intersection.MovingSquare
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# Genus of a connected fiber contained in a member of canonical degree zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hK : (canonicalLine E M).IsNefOnCurves d)
  {ι : Type*} {L : LineCocycle E M ι} (hL : (canonicalLine E M).intersectionNumber d L = 0)

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hK hL hp hc

/-- Vanishing of the member on the fiber suffices at a regular value.
It may also vanish on other fibers or have multiplicity greater than one. -/
theorem genus_one_of_canonical_degree_zero (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    {u : L.sections} (hu : u ≠ 0) (hz : ∀ x, p x = b → u.val x = 0) :
    (regularFiberAtlas e hp b hd).genus = 1 := by
  have D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
  have hv : DividesSection (fiberDivisorSection hp b) u :=
    ((isDefiningSection_fiberDivisorSection hp b hd).dividesSection_iff).mpr hz
  have h : D.degree d (canonicalLine E M) = 0 := by
    rw [D.degree_eq_intersectionNumber]
    exact le_antisymm ((hK.intersection_le_of_divides (L.dense_nonzero hu) hv).trans hL.le)
      (hK.intersection_nonneg D.dense)
  have ha := D.fiber_arithmeticGenus hp b d
  rw [h, arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd (hc b)] at ha
  omega

theorem isEllipticFibration_of_fiber_members
    (hf : ∀ b, ∃ u : L.sections, u ≠ 0 ∧ ∀ x, p x = b → u.val x = 0) :
    IsEllipticFibration E p := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  refine ⟨hp, hp.continuous.isProperMap, inferInstance, hc, d, fun b hd ↦ ?_⟩
  obtain ⟨u, hu, hz⟩ := hf b
  exact genus_one_of_canonical_degree_zero d hK hL hp hc e b hd hu hz

end ComplexGeometry
