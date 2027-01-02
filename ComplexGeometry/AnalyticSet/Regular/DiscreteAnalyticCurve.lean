module

import ComplexGeometry.Manifold.Modification.ProperDominant
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.AnalyticSet.Basic
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Analytic subsets with empty interior on a smooth curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A]
  {Z : Set A}

theorem IsAnalyticSubset.eventually_notMem_curve (h : IsAnalyticSubset ℂ Z)
    (hd : Dense Zᶜ) (a : A) : ∀ᶠ z in 𝓝[≠] a, z ∉ Z := by
  obtain ⟨U,hu,n,g,hg⟩ := h a
  choose f hf he using fun i ↦ exists_local_representative (g i)
  have hn : ∃ i, curveOrderAt (f i) a ≠ ⊤ := by
    by_contra! htop
    have hz := eventually_all.mpr (fun i ↦ curveOrderAt_eq_top.mp (htop i))
    obtain ⟨z,⟨hzu,hzf⟩,hz'⟩ := mem_closure_iff_nhds.mp (hd a) _
      (inter_mem (U.isOpen.mem_nhds hu) hz)
    exact hz' ((hg ⟨z,hzu⟩).mpr fun i ↦ (hf i ⟨z,hzu⟩).symm.trans (hzf i))
  obtain ⟨i,hi⟩ := hn
  filter_upwards [eventually_ne_zero_of_curveOrderAt_ne_top (he i a hu) hi,
    mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hu)] with z hz hz' hZ
  exact hz ((hf i ⟨z,hz'⟩).trans ((hg ⟨z,hz'⟩).mp hZ i))

theorem IsAnalyticSubset.isDiscrete_curve (h : IsAnalyticSubset ℂ Z)
    (hd : Dense Zᶜ) : IsDiscrete Z := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro a ha
  have he := h.eventually_notMem_curve hd a
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp he
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu,ha⟩)⟩
  exact fun y hy ↦ of_not_not fun hn ↦ hU hy.1 hn hy.2

theorem IsAnalyticSubset.finite_curve [CompactSpace A] (h : IsAnalyticSubset ℂ Z)
    (hd : Dense Zᶜ) : Z.Finite :=
  h.isClosed.isCompact.finite (h.isDiscrete_curve hd)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] {f : A → X}

theorem eventually_ne_of_nonconstant_curve [PreconnectedSpace A]
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f) (hn : ∃ a b, f a ≠ f b) (c : A) :
    ∀ᶠ z in 𝓝[≠] c, f z ≠ f c := by
  have hs : IsAnalyticSubset E ({f c} : Set X) :=
    isAnalyticSubset_of_closed_discrete isClosed_singleton (finite_singleton _).isDiscrete
  have hd : f ⁻¹' {f c} ≠ (univ : Set A) := by
    intro he
    obtain ⟨a,b,hab⟩ := hn
    have h (z : A) : f z = f c := show z ∈ f ⁻¹' {f c} from he.symm ▸ mem_univ z
    exact hab ((h a).trans (h b).symm)
  exact (hs.preimage hf).eventually_notMem_curve ((hs.preimage hf).dense_compl hd) c

end ComplexGeometry
