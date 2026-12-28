module

public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Curve.Topology.CurveBetti

/-!
# First Betti number of a regular elliptic fibre
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

theorem firstBettiNumber_regularFibre {a : B}
    (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    firstBettiNumber ↥(p ⁻¹' {a}) = 2 := by
  obtain ⟨e,hg⟩ := f.regular_genus
  let A := regularFibreAtlas e f.holomorphic a hd
  let := A.chartedSpace
  let := A.isManifold
  let := isCompact_iff_compactSpace.mp (f.proper.isCompact_preimage (isCompact_singleton (x := a)))
  let := isConnected_iff_connectedSpace.mp (f.connected a)
  have he : curveGenus ↥(p ⁻¹' {a}) = 1 := hg a hd
  rw [firstBettiNumber_eq_two_mul_curveGenus,he]
  norm_num

end ComplexGeometry.IsEllipticFibration
