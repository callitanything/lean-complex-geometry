module

import ComplexGeometry.Surface.Fibration.VerticalField.VerticalIndex
import ComplexGeometry.Surface.Blowup.Pencil.CriticalWedgeForm
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector

/-!
# Local indices equal the critical lengths on the original surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable {κ : Type*} (R : LineCocycle ℂ RiemannSphere κ)
  (U : ((R.homLine (canonicalLine ℂ RiemannSphere)).pullback D.holomorphic).Hom
    (canonicalLine E (PointBlowup e a)))
  {V : ∀ z : PointBlowup e a, TangentSpace 𝓘(ℂ,E) z}

include D hu hp hs hn ha hv he in
theorem surfaceZero_critical {y : PointBlowup e a} (hy : modelDifferential E ℂ D.projection y = 0)
    {j : κ} (hj : D.projection y ∈ R.domain j) (hU : U.val y ≠ 0)
    {c : PointBlowup e a → ℂ} (hc : ContinuousAt c y) (hc₀ : c y ≠ 0)
    (hV : ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    SurfaceZero V y (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) := by
  obtain ⟨b,l,hb,hl⟩ := D.exists_wedgeForm_of_critical hu hp hs hn ha hv k i he hy
  exact hl.surfaceZero_verticalVector D.holomorphic R U e.toLinearEquiv hj hU hb hc hc₀ hV

end ComplexGeometry.PointBlowup.PencilResolution
