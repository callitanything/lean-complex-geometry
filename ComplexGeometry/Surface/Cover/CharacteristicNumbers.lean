module

public import ComplexGeometry.Surface.Intersection.Pairing.CanonicalDegree
public import ComplexGeometry.LineBundle.Cohomology.EulerEquiv
public import ComplexGeometry.Manifold.Covering.EulerVanishing

/-!
# Transferring Noether's identity between compact surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {p : X → Y}

theorem noether_eq_iff_of_diffeomorph (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  change canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
    canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y
  rw [canonicalSquare_diffeomorph hE hF φ, φ.toHomeomorph.eulerChar_eq,
    structureEulerChar_diffeomorph φ]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- Multiplicativity of the topological Euler characteristic in the
same degree convention as for intersection numbers. -/
theorem eulerChar_of_localDiffeomorph (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    eulerChar X = n * eulerChar Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  have hcov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hp.isLocalHomeomorph
  have hf : ∀ y, Finite ↥(p ⁻¹' {y}) :=
    fun y ↦ Nat.finite_of_card_ne_zero ((hc y).trans_ne hn.ne')
  exact eulerChar_eq_mul_of_isCoveringMap hcov hf hc

variable [ConnectedSpace Y]

/-- For a finite unramified covering, the only comparison needed to
transfer Noether's identity is the holomorphic Euler characteristic. -/
theorem noether_eq_iff_of_localDiffeomorph (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n)
    (hχ : structureEulerChar E X = n * structureEulerChar F Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  change canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
    canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y
  rw [canonicalSquare_of_localDiffeomorph hE hF hp hn hc,
    eulerChar_of_localDiffeomorph hp hn hc, hχ, ← mul_add,
    mul_left_comm (12 : ℤ), mul_right_inj' (Nat.cast_ne_zero.mpr hn.ne')]

end ComplexGeometry
