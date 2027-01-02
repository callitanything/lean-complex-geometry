module

import ComplexGeometry.Surface.Intersection.Pairing.CanonicalDegree
import ComplexGeometry.LineBundle.Cohomology.EulerEquiv
public import ComplexGeometry.Topology.Betti.Euler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Transferring Noether's identity between compact surfaces
-/

public noncomputable section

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

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- For compact Hausdorff complex surfaces related by a biholomorphism, Noether's equality holds
on one surface exactly when it holds on the other. The models and surfaces are in `Type` as in
the canonical-square comparison. -/
theorem noether_eq_iff_of_diffeomorph (hφ : Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y)) :
    canonicalSquare X hE + topologicalEulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + topologicalEulerChar Y = 12 * structureEulerChar F Y := by
  obtain ⟨φ⟩ := hφ
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ hF
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar Y,
    canonicalSquare_diffeomorph hE hF φ, φ.toHomeomorph.eulerChar_eq,
    structureEulerChar_diffeomorph φ]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- A local biholomorphism of constant positive finite degree between compact Hausdorff complex
manifolds multiplies the topological Euler characteristic by that degree. The models and
manifolds are in `Type` as required by the finite CW comparison. -/
theorem eulerChar_of_localDiffeomorph (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    topologicalEulerChar X = n * topologicalEulerChar Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar Y]
  have hcov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hp.isLocalHomeomorph
  have hf : ∀ y, Finite ↥(p ⁻¹' {y}) :=
    fun y ↦ Nat.finite_of_card_ne_zero ((hc y).trans_ne hn.ne')
  exact eulerChar_eq_mul_of_isCoveringMap hcov hf hc

variable [ConnectedSpace Y]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- For a finite unramified covering of compact Hausdorff complex surfaces with connected target,
Noether's equality transfers when the holomorphic Euler characteristic is multiplicative. The
models and surfaces are in `Type` as in the canonical-square comparison. -/
theorem noether_eq_iff_of_localDiffeomorph (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n)
    (hχ : structureEulerChar E X = n * structureEulerChar F Y) :
    canonicalSquare X hE + topologicalEulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + topologicalEulerChar Y = 12 * structureEulerChar F Y := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ hF
  rw [canonicalSquare_of_localDiffeomorph hE hF hp hn hc,
    eulerChar_of_localDiffeomorph hp hn hc, hχ, ← mul_add,
    mul_left_comm (12 : ℤ), mul_right_inj' (Nat.cast_ne_zero.mpr hn.ne')]

end ComplexGeometry
