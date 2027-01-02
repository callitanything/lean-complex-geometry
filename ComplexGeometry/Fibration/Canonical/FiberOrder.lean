module

import ComplexGeometry.Fibration.Canonical.Restriction.RegularFiberComponent
import ComplexGeometry.Manifold.Canonical.Cover.ComponentSubmersion
public import Mathlib.Topology.LocallyConstant.Basic
import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Constancy of the canonical order in a holomorphic family

Local frames are sections on open tubes. Neither their degrees nor
their normalizations need to agree between different neighborhoods.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

variable [T2Space M] [SigmaCompactSpace M] [T2Space B]
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hpr hc

theorem exists_fiberOrder_eq_of_frame {b : B} {W : Opens B} (hb : b ∈ W)
    {n : ℕ} (s : canonicalPower E (fiberTube hp.continuous W) n)
    (hn : 0 < n) (hs : ∀ y, s.val y ≠ 0) :
    ∃ U : Opens B, b ∈ U ∧ U ≤ W ∧ IsConnected (U : Set B) ∧
      0 < fiberOrder e hp hd b ∧ fiberOrder e hp hd b ∣ n ∧
      ∀ c ∈ U, fiberOrder e hp hd c = fiberOrder e hp hd b := by
  obtain ⟨U, hbU, hUW, hUc, hTube, hconn⟩ :=
    exists_tube_connected_componentProjection hp hd hpr hc hb
  let : ConnectedSpace (fiberTube hp.continuous U) := hTube
  let t := canonicalPowerRestrict (fiberTube_mono hp.continuous hUW) n s
  have ht : ∀ y, t.val y ≠ 0 := fun y ↦ hs _
  obtain ⟨x, hx⟩ := (hc b).nonempty
  have hxU : p x ∈ U := by rw [hx]; exact hbU
  obtain ⟨a, _⟩ := CanonicalRoot.surjective_base (s := t) (hn := hn) (hs := ht) ⟨x, hxU⟩
  have heq (c : U) : fiberOrder e hp hd c.val = Nat.card a.componentGroup := by
    let : ConnectedSpace ↥(p ⁻¹' {c.val}) := isConnected_iff_connectedSpace.mp (hc c.val)
    let : CompactSpace ↥(p ⁻¹' {c.val}) := isCompact_iff_compactSpace.mp
      (hpr.isCompact_preimage isCompact_singleton)
    exact fiberOrder_eq_card_componentGroup e hp hd c a (hconn a c).isPreconnected
  have hb' := heq ⟨b, hbU⟩
  refine ⟨U, hbU, hUW, hUc, ?_, ?_, ?_⟩
  · rw [hb']
    exact Nat.card_pos
  · rw [hb']
    exact a.card_componentGroup_dvd
  · intro c hcu
    exact (heq ⟨c, hcu⟩).trans hb'.symm

variable (h : ∀ b : B, ∃ (W : Opens B) (n : ℕ) (s : canonicalPower E (fiberTube hp.continuous W) n),
    b ∈ W ∧ 0 < n ∧ ∀ y, s.val y ≠ 0)

include h

theorem fiberOrder_pos (b : B) : 0 < fiberOrder e hp hd b := by
  obtain ⟨W, n, s, hb, hn, hs⟩ := h b
  obtain ⟨U, hbU, hUW, hUc, hpos, hdvd, heq⟩ :=
    exists_fiberOrder_eq_of_frame e hp hd hpr hc hb s hn hs
  exact hpos

theorem isLocallyConstant_fiberOrder : IsLocallyConstant (fiberOrder e hp hd) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro b
  obtain ⟨W, n, s, hb, hn, hs⟩ := h b
  obtain ⟨U, hbU, hUW, hUc, hpos, hdvd, heq⟩ :=
    exists_fiberOrder_eq_of_frame e hp hd hpr hc hb s hn hs
  filter_upwards [U.isOpen.mem_nhds hbU] with c hcU
  exact heq c hcU

theorem fiberOrder_eq [PreconnectedSpace B] (b c : B) :
    fiberOrder e hp hd b = fiberOrder e hp hd c := by
  exact (isLocallyConstant_fiberOrder e hp hd hpr hc h).apply_eq_of_preconnectedSpace b c

end ComplexGeometry
