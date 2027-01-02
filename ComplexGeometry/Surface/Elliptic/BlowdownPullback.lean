module

import ComplexGeometry.Surface.Elliptic.RegularFiber
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus

/-!
# Elliptic fibrations pulled back along point blowdowns
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X Y B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {n : ℕ} {π : X → Y} {p : Y → B}

omit [T2Space B] in
theorem IsBlowdownSequence.arithmeticGenus_fiber_eq (hπ : IsBlowdownSequence E n π)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (hb : ∃ y, p y ≠ b) :
    arithmeticGenus (fiberDivisorSection (hp.comp hπ.holomorphic) b) =
      arithmeticGenus (fiberDivisorSection hp b) := by
  have := hπ.surjective.compactSpace hπ.holomorphic.continuous
  have : PreconnectedSpace Y := preconnectedSpace_iff_univ.mpr
    (hπ.surjective.range_eq ▸ isPreconnected_range hπ.holomorphic.continuous)
  have hx : ∃ x, p (π x) ≠ b := by
    obtain ⟨y,hy⟩ := hb
    obtain ⟨x,rfl⟩ := hπ.surjective y
    exact ⟨x,hy⟩
  rw [arithmeticGenus_eq (dense_fiberDivisorSection _ b hx),
    arithmeticGenus_eq (dense_fiberDivisorSection hp b hb), hπ.structureEulerChar_eq]
  exact congrArg (_ + ·) (hπ.holomorphicEulerChar_eq
    (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).power (-1)))

/-- The fibers over the images of blow-up centers need not be regular.
One connected regular fiber away from these images suffices. -/
theorem IsEllipticFibration.comp_blowdownSequence [PreconnectedSpace B] (h : IsEllipticFibration E p)
    (hπ : IsBlowdownSequence E n π) : IsEllipticFibration E (p ∘ π) := by
  have := h.nonempty
  let := infinite_curve B
  have hp := h.holomorphic.comp hπ.holomorphic
  have hpr := hp.continuous.isProperMap
  obtain ⟨S,σ,hS,hσ,hr,hl,_⟩ := hπ.isModificationOffFinite.inverse
  obtain ⟨b,hb,hd⟩ := (dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap).inter_open_nonempty
    (p '' S)ᶜ (hS.image p).isClosed.isOpen_compl (hS.image p).exists_notMem
  have hs : p ⁻¹' {b} ⊆ Sᶜ := fun y hy hy' ↦ hb ⟨y,hy',hy⟩
  have he : (p ∘ π) ⁻¹' {b} = σ '' (p ⁻¹' {b}) := by
    ext x
    exact ⟨fun hx ↦ ⟨π x,hx,hl x (hs hx)⟩, by
      rintro ⟨y,hy,rfl⟩
      simpa only [preimage_comp,mem_preimage,hr y (hs hy)] using hy⟩
  have hc : IsConnected ((p ∘ π) ⁻¹' {b}) := he.symm ▸
    (h.connected b).image σ (hσ.contMDiffOn.continuousOn.mono hs)
  obtain ⟨e,_⟩ := h.regular_genus
  apply IsEllipticFibration.of_regularFiber hp hpr h.dimension b hd hc
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨y,rfl⟩ := h.surjective c
  have : PreconnectedSpace Y := preconnectedSpace_iff_univ.mpr
    (hπ.surjective.range_eq ▸ isPreconnected_range hπ.holomorphic.continuous)
  have hg := (hπ.arithmeticGenus_fiber_eq h.holomorphic b ⟨y,hc'⟩).trans (h.arithmeticGenus_eq_one b)
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hpr e b hd hc] at hg
  exact_mod_cast hg

end ComplexGeometry
