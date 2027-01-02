module

public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Basic

/-!
# The canonical square of a minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

theorem MinimalModel.canonicalSquare_eq (M : MinimalModel E X) (hd : Module.finrank ℂ E = 2) :
    canonicalSquare (E := E) M.Space hd = canonicalSquare (E := E) X hd + (M.steps : ℤ) := by
  have h := IsBlowdownSequence.canonicalSquare_eq hd M.sequence
  omega

theorem MinimalModel.canonicalSquare_add_bettiNumber (M : MinimalModel E X)
    (hd : Module.finrank ℂ E = 2) :
    canonicalSquare (E := E) M.Space hd + (bettiNumber M.Space 2).toNat =
      canonicalSquare (E := E) X hd + (bettiNumber X 2).toNat :=
  (M.sequence.canonicalSquare_add_bettiNumber hd).symm

end ComplexGeometry
