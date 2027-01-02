module

import ComplexGeometry.Surface.Blowup.Pencil.CriticalPoints
import ComplexGeometry.LineBundle.Section.Jacobian.SwapBasis
import ComplexGeometry.Surface.Anticanonical.CriticalWedges
import ComplexGeometry.Surface.Intersection.Equation.WedgePullback
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Intersection.Equation.WedgeForm
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.Surface.Anticanonical.TransverseSection
import ComplexGeometry.Surface.Blowup.Pencil.RatioCharts

/-!
# The local form of the pencil at every critical point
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

include D hu hp hs hn ha hv he in
theorem exists_wedgeForm_of_critical {y : PointBlowup e a}
    (hy : modelDifferential E ℂ D.projection y = 0) :
    ∃ (b : RiemannSphere) (l : Basis (Fin 2) ℂ E),
      D.projection y ∈ (chartAt ℂ b).source ∧
      HasWedgeForm l (curveParameter b ∘ D.projection) y
        (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) := by
  obtain ⟨h₀,hb⟩ := (D.critical_iff ha).mp hy
  have hd := isLocalDiffeomorphAt_blowdown e a (p := y) h₀
  by_cases hx : s.val (blowdown e a y) ≠ 0
  · obtain ⟨b,hm,hc⟩ := D.reciprocal_chart hx
    refine ⟨b,k,hm,?_⟩
    have h := hasWedgeForm_critical_ratio hu hp hs hn ha hv k i he hx hb e
    exact ((h.comp (contMDiff_blowdown e a) hd).congr hc).sub_const (chartAt ℂ b b)
  have ht : t.val (blowdown e a y) ≠ 0 := by
    intro h
    have h' : blowdown e a y ∈ commonZeros s t := ⟨not_ne_iff.mp hx,h⟩
    rw [ha] at h'
    exact h₀ h'
  obtain ⟨b,hm,hc⟩ := D.affine_chart ht
  have ha' : commonZeros t s = {a} := by
    rw [← ha]
    ext
    exact and_comm
  have hb' : sectionBracket t s (blowdown e a y) = 0 := by
    rw [sectionBracket_swap,hb,neg_zero]
  have he' : v = i.sectionsEquiv (weightedJacobian (k.reindex (Equiv.swap 0 1)) t s u) := by
    rw [weightedJacobian_reindex_swap,he]
  have h := hasWedgeForm_critical_ratio hu hp (by simpa using hn 0) (ne_smul_swap hs hn)
    ha' hv (k.reindex (Equiv.swap 0 1)) i he' ht hb' e
  rw [weightedJacobian_reindex_swap] at h
  exact ⟨b,_,hm,((h.comp (contMDiff_blowdown e a) hd).congr hc).sub_const (chartAt ℂ b b)⟩

end ComplexGeometry.PointBlowup.PencilResolution
