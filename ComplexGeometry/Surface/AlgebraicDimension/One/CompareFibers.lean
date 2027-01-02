module

import ComplexGeometry.Manifold.Meromorphic.PullbackLaws
public import ComplexGeometry.Manifold.Meromorphic.Pullback
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Fiber sets and functions on the base after descent to a minimal model
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (M : MinimalModel E X) {p : X → B} {q : M.Space → B}

/-- The inverse image of a fiber is the full original fiber. The
equalities are set-theoretic, without discarding exceptional curves. -/
theorem compare_fiber (he : q ∘ M.projection = p) (b : B) :
    M.projection ⁻¹' (q ⁻¹' {b}) = p ⁻¹' {b} ∧
      M.projection '' (p ⁻¹' {b}) = q ⁻¹' {b} := by
  rw [← he,preimage_comp,image_preimage_eq _ M.surjective]
  exact ⟨rfl,rfl⟩

variable [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- Every meromorphic function from the fixed base gives the same
function on the original surface through the descended fibration. -/
theorem compare_elliptic_pullback [FiniteDimensional ℂ E] [ConnectedSpace X]
    (f : IsEllipticFibration E p) (g : IsEllipticFibration E q)
    (he : q ∘ M.projection = p) (u : meromorphicFunctions ℂ B) :
    meromorphicFunctions.pullback f.holomorphic f.surjective u =
      meromorphicFunctions.pullback M.holomorphic M.surjective
        (meromorphicFunctions.pullback g.holomorphic g.surjective u) := by
  subst p
  exact meromorphicFunctions.pullback_comp M.holomorphic M.surjective
    g.holomorphic g.surjective u

end ComplexGeometry.MinimalModel
