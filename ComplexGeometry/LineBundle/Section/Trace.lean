module

public import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Complements of zero divisors of holomorphic sections
-/

public section

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] {L : LineCocycle E X ι}

/-- Local equations use a fixed frame, including for a nontrivial line. -/
theorem isAnalyticComplement_nonzero (s : L.sections) :
    IsAnalyticComplement E ℂ (⟨_, isOpen_nonzero s⟩ : Opens X) := by
  intro x _
  let i := L.indexAt x
  let e := chartAt E x
  let g := L.coeff s.val i ∘ e.symm
  let W := e.target ∩ e.symm ⁻¹' (L.domain i : Set X)
  have he : x ∈ e.source := mem_chart_source E x
  have ho : IsOpen W := e.isOpen_inter_preimage_symm (L.domain i).isOpen
  have hm : e x ∈ W := ⟨e.map_source he, show e.symm (e x) ∈ L.domain i by
    rw [e.left_inv he]; exact L.mem_domain x⟩
  have hh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g W :=
    (L.mem_sections_iff.mp s.property i).comp (contMDiffOn_chart_symm.mono
      inter_subset_left) (fun _ h ↦ h.2)
  have hg := (hh.contDiffOn.differentiableOn (by simp)).analyticAt_of_finiteDimensional
    (ho.mem_nhds hm)
  refine ⟨g, hg, ?_⟩
  filter_upwards [e.open_source.mem_nhds he, (L.domain i).isOpen.mem_nhds
    (L.mem_domain x)] with y hy hy'
  change s.val y ≠ 0 ↔ L.coeff s.val i (e.symm (e y)) ≠ 0
  rw [e.left_inv hy]
  exact (L.coeff_eq_zero_iff s.val hy').not.symm

variable [PreconnectedSpace X]

theorem hasConnectedTrace_nonzero {s : L.sections} (hs : s ≠ 0) :
    HasConnectedTrace {x | s.val x ≠ 0} := by
  apply (isAnalyticComplement_nonzero s).connectedTrace
  by_contra hn
  exact hs (Subtype.ext (funext fun x ↦ of_not_not fun h ↦ hn ⟨x, h⟩))

theorem isPathConnected_nonzero {s : L.sections} (hs : s ≠ 0) :
    IsPathConnected {x | s.val x ≠ 0} := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  apply (isAnalyticComplement_nonzero s).pathConnected
  by_contra hn
  exact hs (Subtype.ext (funext fun x ↦ of_not_not fun h ↦ hn ⟨x, h⟩))

end ComplexGeometry.LineCocycle
