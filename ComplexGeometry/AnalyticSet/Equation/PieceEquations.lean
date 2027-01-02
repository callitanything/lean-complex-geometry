module

import ComplexGeometry.Analysis.Hypersurface.Branches.LabelEquations
import ComplexGeometry.AnalyticSet.Regular.SimpleEquationCriterion
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import SeveralComplexVariables.AnalyticGerm

/-!
# Local chart equations for closures of labeled regular points

One neighborhood and a finite set of labels suffice for the entire family.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The closure of the regular points carrying a given label. -/
def hypersurfacePiece (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) {I : Type*} (l : M → I) (i : I) : Set M :=
  closure {z ∈ hypersurfaceRegularLocus E Z | l z = i}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}
variable {I : Type*} {l : M → I}
  (h : IsAnalyticHypersurface E Z)
  (hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
    z ∈ hypersurfaceRegularLocus E Z → l z = l y)

include h hl

theorem IsAnalyticHypersurface.exists_piece_equations_in_chart (x : M) :
    ∃ (u : I → E → ℂ) (B : Set I), B.Finite ∧
      ∀ᶠ y in 𝓝 x, (y ∈ Z ↔ ∃ i, u i (chartAt E x y) = 0) ∧
        ∀ i, (u i (chartAt E x y) = 0 ↔ y ∈ hypersurfacePiece E Z l i) ∧
          (u i (chartAt E x y) = 0 → i ∈ B) ∧
          ∃ hu : AnalyticAt ℂ (u i) (chartAt E x y), Squarefree (ofAnalyticAt (u i) hu) := by
  classical
  let C := chartAt E x
  have hxC : x ∈ C.source := mem_chart_source E x
  have hxT : C x ∈ C.target := C.map_source hxC
  obtain ⟨F, hF, hn, he⟩ := h.exists_chart_equation (c := x) hxC
  let R : Set E := C.symm ⁻¹' hypersurfaceRegularLocus E Z
  let L : E → I := l ∘ C.symm
  have hlabel : ∀ᶠ q in 𝓝 (C x), q ∈ R → ∀ᶠ p in 𝓝 q, p ∈ R → L p = L q := by
    filter_upwards [C.open_target.mem_nhds hxT] with q hq hqR
    exact (C.continuousAt_symm hq).eventually (hl (C.symm q) hqR)
  have hs : ∀ᶠ q in 𝓝 (C x), q ∈ R → F q = 0 := by
    filter_upwards [he] with q hq hqR
    exact hq.mp hqR.1
  have ht : ∀ᶠ q in 𝓝 (C x), ∀ G : E → ℂ, AnalyticAt ℂ G q → G q = 0 →
      fderiv ℂ G q ≠ 0 → (∀ᶠ p in 𝓝 q, F p = 0 ↔ G p = 0) → q ∈ R := by
    filter_upwards [C.open_target.mem_nhds hxT, eventually_eventually_nhds.mpr he] with q hq heq G hG hG0 hGd hFG
    have hsource : C.symm q ∈ C.source := C.map_target hq
    have hright : C (C.symm q) = q := C.right_inv hq
    apply mem_hypersurfaceRegularLocus_of_chart (c := x) (F := G) hsource
    · change AnalyticAt ℂ G (C (C.symm q))
      rw [hright]; exact hG
    · change G (C (C.symm q)) = 0
      rw [hright]; exact hG0
    · change fderiv ℂ G (C (C.symm q)) ≠ 0
      rw [hright]; exact hGd
    · have hc : Tendsto C (𝓝 (C.symm q)) (𝓝 q) := by
        simpa only [hright] using (C.continuousAt hsource).tendsto
      filter_upwards [hc.eventually (heq.and hFG), C.open_source.mem_nhds hsource] with y hy hys
      change y ∈ Z ↔ G (C y) = 0
      have hh := hy.1.trans hy.2
      change (C.symm (C y) ∈ Z ↔ G (C y) = 0) at hh
      rw [C.left_inv hys] at hh
      exact hh
  obtain ⟨u, B, hB, hU⟩ := exists_local_label_equations hF hn hlabel hs ht
  refine ⟨u, B, hB, ?_⟩
  have hcoord : Tendsto C (𝓝 x) (𝓝 (C x)) := (C.continuousAt hxC).tendsto
  filter_upwards [hcoord.eventually hU, hcoord.eventually he, C.open_source.mem_nhds hxC] with y hy hZ hys
  have htarget : C y ∈ C.target := C.map_source hys
  constructor
  · rw [← hy.1, ← hZ, C.left_inv hys]
  · intro i
    obtain ⟨hzero, hBzero, hsquare⟩ := hy.2 i
    refine ⟨?_, hBzero, hsquare⟩
    rw [hzero]
    change C y ∈ closure (C.symm ⁻¹' {z ∈ hypersurfaceRegularLocus E Z | l z = i}) ↔
      y ∈ closure {z ∈ hypersurfaceRegularLocus E Z | l z = i}
    have hh := C.symm.preimage_closure {z ∈ hypersurfaceRegularLocus E Z | l z = i}
    have heq : C y ∈ closure (C.symm ⁻¹' {z ∈ hypersurfaceRegularLocus E Z | l z = i}) ↔
        C.symm (C y) ∈ closure {z ∈ hypersurfaceRegularLocus E Z | l z = i} := by
      have hk := Set.ext_iff.mp hh (C y)
      simpa only [C.symm_source, mem_inter_iff, mem_preimage, htarget, true_and] using hk.symm
    simpa only [C.left_inv hys] using heq

end ComplexGeometry
