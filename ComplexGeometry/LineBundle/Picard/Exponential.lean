module

public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Log.LogPullback

/-!
# Functoriality of the holomorphic exponential
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The additive formulation of the exponential homomorphism. -/
def exponential (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    holomorphicCohomology E M 1 →+ Additive (PicardGroup E M) where
  toFun x := Additive.ofMul (exponentialClass x)
  map_zero' := congrArg Additive.ofMul exponentialClass_zero
  map_add' x y := congrArg Additive.ofMul (exponentialClass_add x y)

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

theorem exponentialClass_pullback (x : holomorphicCohomology E M 1) :
    exponentialClass (holomorphicCohomologyPullback hf 1 x) =
      pullback hf (exponentialClass x) := by
  obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
  rw [← hu, ← u.pullback_holomorphicClass hf, exponentialClass_holomorphicClass,
    exponentialClass_holomorphicClass, pullback_picardClass]

end PicardGroup

end ComplexGeometry
