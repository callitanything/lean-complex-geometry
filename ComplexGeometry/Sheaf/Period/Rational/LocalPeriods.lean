module

import ComplexGeometry.Sheaf.Period.Primitive.FixedCocycle
public import ComplexGeometry.Sheaf.Period.Rational.PeriodCoordinateClass
public import ANNS.ChapterII.TransitionEdges

/-!
# Simultaneous local primitives for the coordinates of a period class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {I J : Type} [Fintype I] {ι : Type} {U : ι → Opens X}
  [IsManifold 𝓘(ℂ,E) ∞ X]

theorem exists_period_lifts_of_coordinates (b : Basis I ℝ (J → ℂ))
    (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) (I → ℤ)) U 1)
    (hz : d (GX (TopCat.of X) (I → ℤ)) U 1 z = 0)
    (h : ∀ j, constantHolomorphicClass E X (columnCoordinate b j) 1
      (kappa (GX (TopCat.of X) (I → ℤ)) 1 hu (cl z hz)) = 0) :
    ∃ g : ι → X → J → ℂ,
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      ∀ i k x, x ∈ U i → x ∈ U k → periodColumns b (Transition.value z i k x) =
        g k x - g i x := by
  choose a ha he using fun j ↦
    (constantHolomorphicClass_eq_zero_iff_primitive _ hu z hz).mp (h j)
  refine ⟨fun i x j ↦ a j i x, fun i j ↦ ha j i, fun i k x hi hk ↦ ?_⟩
  funext j
  exact he j i k x hi hk

theorem constantHolomorphicClass_eq_zero_of_period_lifts (b : Basis I ℝ (J → ℂ))
    (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) (I → ℤ)) U 1)
    (hz : d (GX (TopCat.of X) (I → ℤ)) U 1 z = 0)
    {g : ι → X → J → ℂ}
    (he : ∀ i k x, x ∈ U i → x ∈ U k → periodColumns b (Transition.value z i k x) =
      g k x - g i x)
    (f : (J → ℂ) →ₗ[ℝ] ℝ)
    (hf : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f (g i y) : ℂ)) x) :
    constantHolomorphicClass E X (Complex.ofRealHom.toAddMonoidHom.comp
      (f.toAddMonoidHom.comp (periodColumns b).toAddMonoidHom)) 1
        (kappa (GX (TopCat.of X) (I → ℤ)) 1 hu (cl z hz)) = 0 := by
  apply (constantHolomorphicClass_eq_zero_iff_primitive _ hu z hz).mpr
  refine ⟨_, hf, fun i k x hi hk ↦ ?_⟩
  change (f (periodColumns b (Transition.value z i k x)) : ℂ) =
    (f (g k x) : ℂ) - (f (g i x) : ℂ)
  rw [he i k x hi hk, map_sub, Complex.ofReal_sub]

end ComplexGeometry
