module

import ComplexGeometry.Surface.Blowup.Pencil.CriticalIndex
import ComplexGeometry.Surface.Blowup.Pencil.CriticalSum
import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceEuler
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Sum the indices of vertical germs at the critical points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle Bundle TauCeti

open scoped TauCeti.ComplexManifold
open Singular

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
theorem eulerChar_eq_twelve_of_vertical_germs
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y))
    (hZ : ∀ y, V y = 0 ↔ modelDifferential E ℂ D.projection y = 0)
    (hL : ∀ y, modelDifferential E ℂ D.projection y = 0 →
      ∃ (j : κ) (c : PointBlowup e a → ℂ), D.projection y ∈ R.domain j ∧ U.val y ≠ 0 ∧
        ContinuousAt c y ∧ c y ≠ 0 ∧
        ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 := by
  have hf := D.finite_critical hu hp hs hn ha hv k i he
  have hz : {y | V y = 0}.Finite := hf.subset fun y hy ↦ (hZ y).mp hy
  let m (y : PointBlowup e a) := localIntersection v (weightedJacobian k s t v) (blowdown e a y)
  have hm : ∀ y, V y = 0 → SurfaceZero V y (m y) := by
    intro y hy
    have h := (hZ y).mp hy
    obtain ⟨j,c,hj,hU,hc,hc₀,hv'⟩ := hL y h
    exact D.surfaceZero_critical hu hp hs hn ha hv k i he R U h hj hU hc hc₀ hv'
  have ht := SurfaceZero.eulerChar_eq_sum (finrank_eq_two e) hV hz m hm
  have hfin : hz.toFinset = hf.toFinset := by ext y; simp [hZ]
  rw [hfin] at ht
  exact ht.trans (D.sum_critical_lengths hu hp hs hn ha hv k i he hk hf)

end ComplexGeometry.PointBlowup.PencilResolution
