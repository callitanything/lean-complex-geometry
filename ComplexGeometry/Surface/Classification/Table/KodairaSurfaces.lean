module

public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# The two kinds of Kodaira surfaces within the sixth class
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (M : MinimalModel E X)

variable [CompactSpace X] [ConnectedSpace X]

theorem kodaira_surface_cases (h : M.HasClass .kodaira) :
    (IsPrimaryKodairaSurface E M.Space ∧ firstBettiNumber X = 3 ∧
      firstPluricanonicalDegree E X = 1) ∨
    (IsSecondaryKodairaSurface E M.Space ∧ firstBettiNumber X = 1 ∧
      (firstPluricanonicalDegree E X = 2 ∨ firstPluricanonicalDegree E X = 3 ∨
       firstPluricanonicalDegree E X = 4 ∨ firstPluricanonicalDegree E X = 6)) := by
  rw [M.firstBettiNumber_eq]
  change IsKodairaSurface E M.Space at h
  rcases h with hp | hs
  · exact .inl ⟨hp,hp.2.1,(M.firstPluricanonicalDegree_eq_order
      (by rw [hp.canonicalOrder_eq_one]; decide)).trans hp.canonicalOrder_eq_one⟩
  refine .inr ⟨hs,hs.firstBettiNumber_eq_one,?_⟩
  rw [M.firstPluricanonicalDegree_eq_order hs.canonicalOrder_pos]
  exact hs.canonicalOrder_cases


end ComplexGeometry.MinimalModel
