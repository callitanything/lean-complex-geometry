module

import ComplexGeometry.Surface.Blowup.Pencil.CriticalPoints
import ComplexGeometry.Surface.Anticanonical.CriticalLength
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine

/-!
# The sum of the pulled critical lengths on the blowup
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

include D hu hp hs hn ha hv he

theorem finite_critical : {y | modelDifferential E ℂ D.projection y = 0}.Finite :=
  (D.bijOn_critical ha).finite_iff_finite.mpr
    (finite_critical_set_of_pencil hu hp hs hn ha hv k i he)

theorem sum_critical_lengths
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hf : {y | modelDifferential E ℂ D.projection y = 0}.Finite) :
    ∑ y ∈ hf.toFinset,
      (localIntersection v (weightedJacobian k s t v) (blowdown e a y) : ℤ) = 12 := by
  have h := D.bijOn_critical ha
  have hg := h.finite_iff_finite.mp hf
  refine Eq.trans ?_ (sum_localIntersection_critical_set hu hp hs hn ha hv k i he hk hg)
  refine Finset.sum_bij (fun y _ ↦ blowdown e a y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun _ hy ↦ hg.mem_toFinset.mpr (h.mapsTo (hf.mem_toFinset.mp hy))
  · exact fun _ hy _ hz heq ↦ h.injOn (hf.mem_toFinset.mp hy) (hf.mem_toFinset.mp hz) heq
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h.surjOn (hg.mem_toFinset.mp hx)
    exact ⟨y,hf.mem_toFinset.mpr hy,hxy⟩

end ComplexGeometry.PointBlowup.PencilResolution
