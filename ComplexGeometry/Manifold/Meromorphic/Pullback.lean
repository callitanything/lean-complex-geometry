module

public import ComplexGeometry.LineBundle.Meromorphic.PullbackSections
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Manifold.Meromorphic.Field

/-!
# The complex algebra homomorphism induced by a holomorphic surjection
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open MeromorphicFunction

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [ConnectedSpace X] (hs : Surjective p)

namespace meromorphicFunctions

/-- Pull back global meromorphic functions by a holomorphic surjection.
Only common local quotients are used at exceptional fibers. -/
def pullback : meromorphicFunctions F Y →ₐ[ℂ] meromorphicFunctions E X where
  toFun f := (existsUnique_isPullback hp hs f).exists.choose
  map_zero' := by
    refine (existsUnique_isPullback hp hs 0).exists.choose_spec.unique ?_ hp.continuous
    simpa only [map_zero] using isPullback_algebraMap (E := E) (F := F) p 0
  map_one' := by
    refine (existsUnique_isPullback hp hs 1).exists.choose_spec.unique ?_ hp.continuous
    simpa only [map_one] using isPullback_algebraMap (E := E) (F := F) p 1
  map_add' f g :=
    (existsUnique_isPullback hp hs (f + g)).exists.choose_spec.unique
      ((existsUnique_isPullback hp hs f).exists.choose_spec.add
        (existsUnique_isPullback hp hs g).exists.choose_spec) hp.continuous
  map_mul' f g :=
    (existsUnique_isPullback hp hs (f * g)).exists.choose_spec.unique
      ((existsUnique_isPullback hp hs f).exists.choose_spec.mul
        (existsUnique_isPullback hp hs g).exists.choose_spec) hp.continuous
  commutes' c :=
    (existsUnique_isPullback hp hs (algebraMap ℂ (meromorphicFunctions F Y) c)).exists.choose_spec.unique
      (isPullback_algebraMap p c) hp.continuous

theorem isPullback_pullback (f : meromorphicFunctions F Y) :
    IsPullback p f (pullback hp hs f) :=
  (existsUnique_isPullback hp hs f).exists.choose_spec

theorem pullback_injective [ConnectedSpace Y] : Injective (pullback hp hs) :=
  (pullback hp hs).injective

end meromorphicFunctions

include hp hs in
/-- Algebraic dimension is monotone under holomorphic surjections. -/
theorem algebraicDimension_le_of_surjective [ConnectedSpace Y] :
    algebraicDimension F Y ≤ algebraicDimension E X :=
  trdeg_le_of_injective _ (meromorphicFunctions.pullback_injective hp hs)

end ComplexGeometry
