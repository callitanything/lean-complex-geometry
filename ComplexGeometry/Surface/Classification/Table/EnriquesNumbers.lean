module

public import ComplexGeometry.Surface.Classification.Table.EnriquesCover

/-!
# Numerical equivalences for the two torsion rows with vanishing first Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- In particular this provides a component on which to use the preceding
comparisons, without having to supply a frame as an extra hypothesis. -/
theorem IsEnriquesSurface.exists_double_root (h : IsEnriquesSurface E X) :
    ∃ (s : canonicalPower E X (2 : ℕ)) (hs : ∀ x, s.val x ≠ 0),
      Nonempty (CanonicalRoot s (by decide : 0 < 2) hs) := by
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E X ((2 : ℕ) : ℤ)).mpr (by rw [h.2.2]))
  have := h.1.connected
  exact ⟨⟨g, hg⟩, hs, inferInstance⟩

theorem eulerChar_eq_add_two_iff (d : finrank ℂ E = 2) (hb : firstBettiNumber X = 0)
    (k : ℕ) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = k + 2 ↔ bettiNumber X 2 = (k : ℕ∞) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = k + 2 ↔ _
  rw [surface_eulerChar d, hb, ENat.toNat_zero]
  constructor
  · intro he
    have h : (bettiNumber X 2).toNat = k := by omega
    exact (ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)).symm.trans
      (congrArg Nat.cast h)
  · intro he
    rw [he, ENat.toNat_natCast]
    omega

theorem IsK3Surface.eulerChar_eq_twentyFour_iff (h : IsK3Surface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 24 ↔ bettiNumber X 2 = 22 := by
  simpa using eulerChar_eq_add_two_iff h.1.dimension h.firstBettiNumber_eq_zero 22

theorem IsEnriquesSurface.eulerChar_eq_twelve_iff (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 12 ↔ bettiNumber X 2 = 10 := by
  simpa using eulerChar_eq_add_two_iff h.1.dimension h.2.1 10

end ComplexGeometry
