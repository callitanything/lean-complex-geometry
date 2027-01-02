module

import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Extending nonvanishing from one compact fiber

A proper map takes the closed zero set to a closed subset of the base.
The coefficients in preferred frames need not be continuous.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
  {p : M → B} (hp : Continuous p) {U W : Opens B}

theorem fiberTube_mono (h : U ≤ W) : fiberTube hp U ≤ fiberTube hp W := by
  intro x hx
  exact h hx

variable (hpr : IsProperMap p) (b : W)

include hpr in
theorem exists_subtube_of_isOpen {s : Set (fiberTube hp W)} (ho : IsOpen s)
    (h : tubeProjection hp W ⁻¹' {b} ⊆ s) :
    ∃ U : Opens B, b.val ∈ U ∧ ∃ hUW : U ≤ W,
      ∀ y : fiberTube hp U, Opens.inclusion (fiberTube_mono hp hUW) y ∈ s := by
  let q := tubeProjection hp W
  let V : Set W := (q '' sᶜ)ᶜ
  have hV : IsOpen V := ((isProperMap_tubeProjection hp hpr W).isClosedMap _ ho.isClosed_compl).isOpen_compl
  have hb : b ∈ V := by
    rintro ⟨y, hy, hyb⟩
    exact hy (h hyb)
  let U : Opens B := ⟨Subtype.val '' V, W.isOpen.isOpenMap_subtypeVal _ hV⟩
  have hUW : U ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact z.property
  refine ⟨U, ⟨b, hb, rfl⟩, hUW, ?_⟩
  intro y
  have hy : q (Opens.inclusion (fiberTube_mono hp hUW) y) ∈ V := by
    obtain ⟨z, hz, heq⟩ := y.property
    have hh : q (Opens.inclusion (fiberTube_mono hp hUW) y) = z := Subtype.ext heq.symm
    rw [hh]
    exact hz
  by_contra hn
  exact hy ⟨Opens.inclusion (fiberTube_mono hp hUW) y, hn, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

include hpr in
theorem exists_tube_frame_of_fiber {m : ℤ}
    (s : canonicalPower E (fiberTube hp W) m)
    (hs : ∀ y, tubeProjection hp W y = b → s.val y ≠ 0) :
    ∃ U : Opens B, b.val ∈ U ∧ ∃ hUW : U ≤ W,
      ∀ y, (canonicalPowerRestrict (fiberTube_mono hp hUW) m s).val y ≠ 0 := by
  obtain ⟨U, hb, hUW, hnonzero⟩ := exists_subtube_of_isOpen hp hpr b
    (isOpen_nonzero_canonicalPower s.property) (by
      intro y hy
      exact hs y hy)
  exact ⟨U, hb, hUW, fun y ↦ hnonzero y⟩

end ComplexGeometry
