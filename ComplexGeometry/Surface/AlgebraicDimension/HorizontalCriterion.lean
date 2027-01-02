module

import ComplexGeometry.Surface.Fibration.Intersection.HorizontalComponent
import ComplexGeometry.Surface.Intersection.PositiveTest
import ComplexGeometry.Surface.AlgebraicDimension.VerticalHypersurface
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.LineBundle.Growth.Characterization

/-!
# Algebraic dimension two detected by a horizontal curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (d : finrank ℂ E = 2)

include hp hs d

/-- A compact connected normalized curve mapping onto the base is enough.
There is no assumption on the connectedness of the fibers of the surface map. -/
theorem algebraicDimension_eq_two_iff_horizontal_curve :
    algebraicDimension E M = 2 ↔
      ∃ S : Set M, IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S ∧
        ∃ Y : CompactNormalization E S, Surjective (p ∘ Y.map) := by
  constructor
  · intro ha
    have := hs.compactSpace hp.continuous
    let b := Classical.arbitrary B
    obtain ⟨A,s,t,h,hf,_,hA,_⟩ := exists_positive_pencil d ha
    have hne : s ≠ 0 := by
      obtain ⟨x,hx⟩ := h.nonempty
      intro he
      exact hx (by rw [he]; rfl)
    have hp' := intersection_pos_of_unbounded_sections d hne hf hA (unbounded_sections_fiber hp hs b)
    rw [intersectionNumber_comm] at hp'
    let D := IsCompactDivisor.of_dense h
    obtain ⟨i,hi⟩ := D.exists_horizontal_component hp b d hp'.ne'
    exact ⟨i.val, D.component i, i.property.1.1, D.normalization i d, hi⟩
  rintro ⟨S,hS,_,Y,hY⟩
  have hsurf : IsCompactComplexSurface E M :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩
  by_contra hn
  have hl : algebraicDimension E M ≤ 1 := by
    rcases hsurf.algebraicDimension_cases with h | h | h
    · simp [h]
    · exact h.le
    exact (hn h).elim
  have hf := finite_image_hypersurface_of_algebraicDimension_le_one d hl hp hs hS
  have he : p '' S = univ := Set.eq_univ_of_forall fun b ↦ by
    obtain ⟨y,hy⟩ := hY b
    exact ⟨Y.map y, Y.mem y, hy⟩
  let := infinite_curve B
  exact infinite_univ (he ▸ hf)

end ComplexGeometry
