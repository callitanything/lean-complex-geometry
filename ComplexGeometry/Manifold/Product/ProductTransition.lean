module

public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Manifold.Product.ComplexProductModel
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-!
# The canonical transition in product charts

Use this equality only on the overlap where the two factor changes
are differentiable.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D X B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace B] [ChartedSpace D B]
  [IsManifold 𝓘(ℂ, F) ∞ X] [IsManifold 𝓘(ℂ, D) ∞ B]

attribute [local instance] productCharts isManifold_product

theorem tangentCoordChange_product (p q x : X × B) (hp : x ∈ (chartAt (F × D) p).source)
    (hq : x ∈ (chartAt (F × D) q).source) :
    tangentCoordChange 𝓘(ℂ, F × D) p q x =
      (tangentCoordChange 𝓘(ℂ, F) p.1 q.1 x.1).prodMap
        (tangentCoordChange 𝓘(ℂ, D) p.2 q.2 x.2) := by
  change x.1 ∈ (chartAt F p.1).source ∧ x.2 ∈ (chartAt D p.2).source at hp
  change x.1 ∈ (chartAt F q.1).source ∧ x.2 ∈ (chartAt D q.2).source at hq
  have h₁ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, F))
    (x := p.1) (y := q.1) (z := x.1) (by simpa only [extChartAt_source, mem_inter_iff] using And.intro hp.1 hq.1)
  have h₂ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, D))
    (x := p.2) (y := q.2) (z := x.2) (by simpa only [extChartAt_source, mem_inter_iff] using And.intro hp.2 hq.2)
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h₁ h₂
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (h₁.prodMap ((extChartAt 𝓘(ℂ, F) p.1) x.1, (extChartAt 𝓘(ℂ, D) p.2) x.2) h₂).fderiv

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]

theorem transition_product (p q x : X × B) (hp : x ∈ (chartAt (F × D) p).source)
    (hq : x ∈ (chartAt (F × D) q).source) :
    transition (F × D) p q x =
      transition F p.1 q.1 x.1 * transition D p.2 q.2 x.2 := by
  unfold transition
  rw [tangentCoordChange_product q p x hq hp]
  exact LinearMap.det_prodMap _ _

end ComplexGeometry
