module

public import ComplexGeometry.Surface.Classification.Table.OrderColumn
public import ComplexGeometry.Surface.Classification.Table.EulerRows
public import ComplexGeometry.Surface.Classification.Table.Membership
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerBetti
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Recognizing K3 and Enriques models by the canonical order and the Euler number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

/-- Among the torsion rows, only K3 and Enriques surfaces can have
nonzero topological Euler characteristic. -/
theorem k3_or_enriques_of_hasClass (hc : M.HasClass c)
    (hn : 0 < canonicalOrder E M.Space) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    eulerChar M.Space ≠ 0 → IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space := by
  intro he
  have hu := M.permitsCanonicalOrder hc
  cases c <;> simp only [SurfaceClass.PermitsCanonicalOrder] at hu
  · omega
  · omega
  · omega
  · exact Or.inr hc
  · exact (he (M.eulerChar_zero_of_bundle_classes (.inr (.inl hc)))).elim
  · exact (he (M.eulerChar_zero_of_bundle_classes (.inr (.inr hc)))).elim
  · exact Or.inl hc
  · exact (he (M.eulerChar_zero_of_bundle_classes (.inl hc))).elim
  · omega
  · omega

theorem k3_iff_of_hasClass (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsK3Surface E M.Space ↔ canonicalOrder E M.Space = 1 ∧ eulerChar M.Space ≠ 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  constructor
  · intro h
    have hle : 2 ≤ eulerChar M.Space :=
      two_le_eulerChar_of_firstBettiNumber_zero M.finrank h.firstBettiNumber_eq_zero
    exact ⟨h.2.1, by omega⟩
  · rintro ⟨hn, he⟩
    rcases M.k3_or_enriques_of_hasClass hc (by omega) he with h | h
    · exact h
    · exact ((by decide : (1 : ℕ) ≠ 2) (hn.symm.trans h.2.2)).elim

theorem enriques_iff_of_hasClass (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsEnriquesSurface E M.Space ↔ canonicalOrder E M.Space = 2 ∧ eulerChar M.Space ≠ 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  constructor
  · intro h
    have hle : 2 ≤ eulerChar M.Space :=
      two_le_eulerChar_of_firstBettiNumber_zero M.finrank h.2.1
    exact ⟨h.2.2, by omega⟩
  · rintro ⟨hn, he⟩
    rcases M.k3_or_enriques_of_hasClass hc (by omega) he with h | h
    · exact ((by decide : (1 : ℕ) ≠ 2) (h.2.1.symm.trans hn)).elim
    · exact h

end ComplexGeometry.MinimalModel
