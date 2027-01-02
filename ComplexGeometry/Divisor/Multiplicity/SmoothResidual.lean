module

import ComplexGeometry.Surface.Intersection.Local.IntersectionBranch
import ComplexGeometry.Divisor.Equation.DivisorClosure
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Manifold.Embedding.SliceAtlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The residual divisor along a connected smooth curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E X : Type} {ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {C S : Set X} {x : X}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {A : LineCocycle E X ν}
  {s : L.sections} {t : K.sections} {w : A.sections} (e : E ≃L[ℂ] ℂ × ℂ)

omit [T2Space X] in
theorem IsDefiningSection.multiplicityAt (hs : IsDefiningSection s C)
    (hx : x ∈ C) (d : finrank ℂ E = 2) : L.multiplicityAt s x = 1 := by
  let f : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,d])
  have hz := (hs.zero_iff x).mpr hx
  exact (multiplicityAt_eq_one_iff f hz).mpr (hs.transverse x hz)

omit [FiniteDimensional ℂ E] [T2Space X] in
theorem IsolatedCommonZeroAt.ne_zero_of_le [T1Space X]
    (h : IsolatedCommonZeroAt s t x) (d : 2 ≤ finrank ℂ E)
    (hle : ∀ᶠ y in 𝓝 x, t.val y = 0 → s.val y = 0) : t.val x ≠ 0 := by
  intro hx
  have hz : x ∈ {y | t.val y = 0} := hx
  rw [zeroSet_closure_of_finite (S := {x}) d ((Set.finite_singleton x).inter_of_left _)] at hz
  apply mem_closure_iff_frequently.mp hz
  filter_upwards [h,hle] with y hy he hy'
  exact hy'.2 (hy (he hy'.1) hy'.1)

namespace IsDefiningSection

omit [T2Space X] in
include e in
theorem isolatedCommonZeroAt_of_connected (hs : IsDefiningSection s C)
    (hc : IsConnected C) (hx : x ∈ C) (ht : ∃ z ∈ C, t.val z ≠ 0) :
    IsolatedCommonZeroAt s t x := by
  let hC := hs.isSmoothHypersurface e.toLinearEquiv
  let := hC.embeddedAtlas.chartedSpace
  let := hC.embeddedAtlas.isManifold
  let := isConnected_iff_connectedSpace.mp hc
  let hi := hC.embeddedAtlas.contMDiff_val
  have hs' : IsDefiningSection s (range (Subtype.val : C → X)) := by
    rw [Subtype.range_coe]
    exact hs
  have hn : K.pullbackSections hi t ≠ 0 := by
    obtain ⟨z,hz,h⟩ := ht
    exact fun he ↦ h (congrFun (congrArg Subtype.val he) ⟨z,hz⟩)
  exact (hs'.isolatedCommonZeroAt_iff hi Topology.IsEmbedding.subtypeVal
    (b := (⟨x,hx⟩ : C))).mpr ((K.pullback hi).vanishingOrder_ne_top hn _)

include e in
theorem residual_ne_zero_iff (hs : IsDefiningSection s C)
    (hc : IsConnected C) (hx : x ∈ C) {n : ℕ} {u : (L.power n).Hom K}
    (hu : u.mapSections (L.powSection s n) = t) (hn : ∃ z ∈ C, u.val z ≠ 0) :
    u.val x ≠ 0 ↔ ∀ᶠ y in 𝓝 x, t.val y = 0 → y ∈ C := by
  subst t
  constructor
  · intro hu
    filter_upwards [(isOpen_nonzero u).mem_nhds hu] with y hy hz
    rw [Hom.mapSections_apply,powSection_apply] at hz
    exact (hs.zero_iff y).mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hy))
  · intro h
    apply (hs.isolatedCommonZeroAt_of_connected e hc hx hn).ne_zero_of_le
      (by rw [e.toLinearEquiv.finrank_eq]; simp [finrank_prod])
    filter_upwards [h] with y hy hv
    exact (hs.zero_iff y).mpr (hy (by rw [Hom.mapSections_apply,hv,zero_mul]))

end IsDefiningSection

end LineCocycle

end ComplexGeometry
