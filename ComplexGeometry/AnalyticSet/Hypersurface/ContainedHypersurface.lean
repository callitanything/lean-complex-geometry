module

import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Component.IrreducibleClosure
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover

/-!
# Containment of hypersurfaces detects whole components
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {H Z : Set M}

/-- A hypersurface contained in a second one agrees with it near points
arbitrarily close to any one of its points. -/
theorem IsAnalyticHypersurface.frequently_eq_of_subset
    (h : IsAnalyticHypersurface E Z) (ha : IsAnalyticHypersurface E H)
    (hi : H ⊆ Z) {x : M} (hx : x ∈ H) :
    ∃ᶠ y in 𝓝 x, y ∈ H ∧ ∀ᶠ z in 𝓝 y, z ∈ Z ↔ z ∈ H := by
  obtain ⟨L, s, hs⟩ := h.exists_reduced_section
  obtain ⟨K, t, ht⟩ := ha.exists_reduced_section
  let f := L.coeff s.val (L.indexAt x)
  let q := K.coeff t.val (K.indexAt x)
  have hf : IsReducedEquationAt E Z f x := hs _ _ (L.mem_domain x)
  have hq : IsReducedEquationAt E H q x := ht _ _ (K.mem_domain x)
  have hfH : ∀ᶠ y in 𝓝 x, y ∈ H → f y = 0 := by
    filter_upwards [hf.support] with y hy hyH
    exact hy.mp (hi hyH)
  obtain ⟨g, hg, hfg⟩ := hq.divides f hf.regular hfH
  have hgH : ∃ᶠ y in 𝓝 x, y ∈ H ∧ g y ≠ 0 := by
    by_contra hn
    have hzero : ∀ᶠ y in 𝓝 x, y ∈ H → g y = 0 := by
      simpa only [not_frequently, not_and, not_ne_iff] using hn
    obtain ⟨k, hk, hgk⟩ := hq.divides g hg hzero
    have hgZ : ∀ᶠ y in 𝓝 x, y ∈ Z → g y = 0 := by
      filter_upwards [hf.support, hfg, hgk] with y hy hyf hyg hyZ
      have hz : f y = 0 := hy.mp hyZ
      change f y = q y * g y at hyf
      change g y = q y * k y at hyg
      rcases mul_eq_zero.mp (hyf.symm.trans hz) with hq0 | hg0
      · rw [hq0, zero_mul] at hyg
        exact hyg
      · exact hg0
    obtain ⟨v, hv, hgv⟩ := hf.divides g hg hgZ
    have he : ∀ᶠ y in 𝓝 x, f y = (q y * v y) * f y := by
      filter_upwards [hfg, hgv] with y hyf hyg
      change f y = q y * g y at hyf
      change g y = f y * v y at hyg
      calc
        f y = q y * g y := hyf
        _ = (q y * v y) * f y := by rw [hyg]; ring
    have hval := LocallyAssociatedAt.unique_value hf.nonzero continuousAt_const
      (hq.regular.mul hv).continuousAt (Filter.Eventually.of_forall (fun y ↦ (one_mul (f y)).symm)) he
    have hqx : q x = 0 := hq.support.self_of_nhds.mp hx
    have hcontr : q x * v x = 1 := by simpa using hval.symm
    rw [hqx, zero_mul] at hcontr
    exact zero_ne_one hcontr
  have hgcont : ∀ᶠ y in 𝓝 x, ContinuousAt g y := by
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) (1 : ℕ∞ω) g x := hg.of_le (by simp)
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hh] with y hy
    exact hy.continuousAt
  have hevent : ∀ᶠ y in 𝓝 x, g y ≠ 0 →
      ∀ᶠ z in 𝓝 y, z ∈ Z ↔ z ∈ H := by
    filter_upwards [eventually_eventually_nhds.mpr (hf.support.and (hq.support.and hfg)),
      hgcont] with y hy hcy hgy
    filter_upwards [hy, hcy.eventually_ne hgy] with z ⟨hzf, hzq, hzg⟩ hzne
    change f z = q z * g z at hzg
    rw [hzf, hzq, hzg, mul_eq_zero]
    simp [hzne]
  exact (hgH.and_eventually hevent).mono (fun y ⟨hy, he⟩ ↦ ⟨hy.1, he hy.2⟩)

theorem IsAnalyticHypersurface.exists_component_subset
    (h : IsAnalyticHypersurface E Z) (ha : IsAnalyticHypersurface E H)
    (hi : H ⊆ Z) (hn : H.Nonempty) :
    ∃ S ∈ analyticComponents E Z, S ⊆ H := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hyH, hyEq⟩ := (h.frequently_eq_of_subset ha hi hx).exists
  obtain ⟨W, hW, hWo, hyW⟩ := mem_nhds_iff.mp hyEq
  have hyZ : y ∈ Z := hi hyH
  have hycl : y ∈ closure (hypersurfaceRegularLocus E Z) := h.closure_regularLocus.symm ▸ hyZ
  obtain ⟨z, hzW, hzR⟩ := mem_closure_iff_nhds.mp hycl W (hWo.mem_nhds hyW)
  let T := connectedComponentIn (hypersurfaceRegularLocus E Z) z
  have ht : T ∈ regularComponents E Z := ⟨z, hzR, rfl⟩
  have hzT : z ∈ T := mem_connectedComponentIn hzR
  have hsub : T ⊆ H := by
    rcases ha.isAnalyticSubset.subset_or_closure_diff ht with hTH | hTH
    · exact hTH
    · exfalso
      have hzcl : z ∈ closure (T \ H) := hTH.symm ▸ subset_closure hzT
      obtain ⟨w, hwW, hw⟩ := mem_closure_iff_nhds.mp hzcl W (hWo.mem_nhds hzW)
      have hwZ : w ∈ Z := (connectedComponentIn_subset _ _ hw.1).1
      exact hw.2 ((hW hwW).mp hwZ)
  refine ⟨closure T, ?_, ?_⟩
  · rw [h.analyticComponents_eq]
    exact ⟨T, ht, rfl⟩
  · exact closure_minimal hsub ha.isAnalyticSubset.isClosed

end ComplexGeometry
