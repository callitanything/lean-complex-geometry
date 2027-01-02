module

import ComplexGeometry.Sheaf.Function.HolomorphicValues
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Injectivity for real coefficient groups on compact complex manifolds
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M] [T2Space M]

variable (E M)

theorem injective_singularToHolomorphic_one {G : Type} [AddCommGroup G] (φ : G →+ ℂ)
    (hi : Injective φ) (hr : ∀ g, (φ g).im = 0) :
    Injective (singularToHolomorphic E M φ 1) := by
  have h := (holomorphicValues_extends E M φ).injective_H_one hi hr
  exact h.comp (SingularEdge.sheaf (X := TopCat.of M)
    (locallyContractible_of_real_model E M) G 1).symm.injective

theorem injective_realToHolomorphic_one :
    Injective (singularToHolomorphic E M Complex.ofRealHom.toAddMonoidHom 1) := by
  apply injective_singularToHolomorphic_one E M
  · intro a b hab
    exact Complex.ofReal_injective hab
  · intro g
    simp

theorem injective_rationalToHolomorphic_one :
    Injective (rationalToHolomorphic E M 1) := by
  have h := injective_singularToHolomorphic_one E M (Rat.castHom ℂ).toAddMonoidHom
    (by intro a b hab; change (a : ℂ) = (b : ℂ) at hab; exact_mod_cast hab) (by intro g; simp)
  exact h.comp (rationalCohomologyEquiv M 1).injective

theorem injective_integralToHolomorphic_one :
    Injective (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1) := by
  apply injective_singularToHolomorphic_one E M
  · intro a b hab
    change (a : ℂ) = (b : ℂ) at hab
    exact_mod_cast hab
  · intro g
    simp

end ComplexGeometry
