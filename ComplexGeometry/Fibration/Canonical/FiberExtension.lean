module

public import ComplexGeometry.Fibration.Canonical.FiberOrder
public import ComplexGeometry.Fibration.Residue.FiberRestriction

/-!
# Local extension and canonical order

A local section with nonzero restriction is enough. In particular no
single choice of a generator over a prescribed base open is required.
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

omit [T2Space M] [SigmaCompactSpace M] [T2Space B] in
theorem exists_tube_frame_iff_nonzero_restriction (b : B) (m : ℤ)
    (hpos : 0 < fiberOrder e hp hd b) :
    (∃ (W : Opens B) (s : canonicalPower E (fiberTube hp.continuous W) m),
      b ∈ W ∧ ∀ y, s.val y ≠ 0) ↔
    (∃ (W : Opens B) (hb : b ∈ W) (s : canonicalPower E (fiberTube hp.continuous W) m),
      fiberRestrictionFromTube e hp hd ⟨b, hb⟩ m s ≠ 0) := by
  constructor
  · rintro ⟨W, s, hb, hs⟩
    refine ⟨W, hb, s, ?_⟩
    obtain ⟨x, hx⟩ := (hc b).nonempty
    have hn := (fiberRestrictionFromTube_ne_zero_iff e hp hd ⟨b, hb⟩ m s ⟨x, hx⟩).mpr (hs _)
    intro heq
    apply hn
    exact congrArg (fun t ↦ t.val ⟨x, hx⟩) heq
  · rintro ⟨W, hb, s, hs⟩
    let : ConnectedSpace ↥(p ⁻¹' {b}) := isConnected_iff_connectedSpace.mp (hc b)
    let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
      (hpr.isCompact_preimage isCompact_singleton)
    obtain ⟨U, hbU, hUW, hnonzero⟩ :=
      exists_tube_frame_of_nonzero_restriction e hp hd ⟨b, hb⟩ hpr hpos s hs
    exact ⟨U, canonicalPowerRestrict (fiberTube_mono hp.continuous hUW) m s, hbU, hnonzero⟩

variable (hpos : ∀ b, 0 < fiberOrder e hp hd b)
  (h : ∀ b : B, ∃ (W : Opens B) (hb : b ∈ W) (n : ℕ)
      (s : canonicalPower E (fiberTube hp.continuous W) n),
    0 < n ∧ fiberRestrictionFromTube e hp hd ⟨b, hb⟩ n s ≠ 0)

include hpos h

theorem isLocallyConstant_fiberOrder_of_extension :
    IsLocallyConstant (fiberOrder e hp hd) := by
  apply isLocallyConstant_fiberOrder e hp hd hpr hc
  intro b
  obtain ⟨W, hb, n, s, hn, hs⟩ := h b
  obtain ⟨U, t, hbU, ht⟩ :=
    (exists_tube_frame_iff_nonzero_restriction e hp hd hpr hc b n (hpos b)).mpr ⟨W, hb, s, hs⟩
  exact ⟨U, n, t, hbU, hn, ht⟩

theorem fiberOrder_eq_of_extension [PreconnectedSpace B] (b c : B) :
    fiberOrder e hp hd b = fiberOrder e hp hd c := by
  exact (isLocallyConstant_fiberOrder_of_extension e hp hd hpr hc hpos h).apply_eq_of_preconnectedSpace b c

end ComplexGeometry
