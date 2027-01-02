module

import ComplexGeometry.Manifold.Extension.DiscreteHartogs
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Extension.Hartogs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A hypersurface is the closure of its complement outside a closed set of codimension two

Extend the reciprocal of a local equation by Hartogs. This argument
applies to nonreduced equations as well.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem zeroSet_closure_of_codimTwo {S : Set X}
    (hc : HasCodimTwoCharts E (S ∩ {x | s.val x = 0}))
    (hcl : IsClosed (S ∩ {x | s.val x = 0})) :
    {x | s.val x = 0} = closure ({x | s.val x = 0} \ S) := by
  let Z := {x | s.val x = 0}
  have hz : IsClosed Z := by
    rw [← isOpen_compl_iff]
    exact isOpen_nonzero s
  refine Set.Subset.antisymm ?_ (closure_minimal sdiff_subset hz)
  intro x hx
  by_contra hn
  let U := (closure (Z \ S))ᶜ ∩ (L.domain (L.indexAt x) : Set X)
  have hu : IsOpen U := isClosed_closure.isOpen_compl.inter (L.domain _).isOpen
  have hxu : x ∈ U := ⟨hn,L.mem_domain x⟩
  let f := L.coeff s.val (L.indexAt x)
  have hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ f U :=
    (L.mem_sections_iff.mp s.property _).mono inter_subset_right
  have he (y : X) (hy : y ∈ U \ (S ∩ Z)) : f y ≠ 0 := by
    intro he
    have hyz : y ∈ Z := (L.coeff_eq_zero_iff s.val hy.1.2).mp he
    exact hy.1.1 (subset_closure ⟨hyz,fun h ↦ hy.2 ⟨h,hyz⟩⟩)
  have hv : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ 1 / f y) (U \ (S ∩ Z)) :=
    contMDiffOn_const.div₀ (hf.mono sdiff_subset) he
  obtain ⟨g,hg,hgf,_⟩ := hc.exists_extension hcl hu hv
  have ha := ((hf.continuousOn.continuousAt (hu.mem_nhds hxu)).mul
    (hg.continuousOn.continuousAt (hu.mem_nhds hxu))).eventually_ne
      (show f x * g x ≠ 1 by simp [f,show s.val x = 0 from hx])
  obtain ⟨y,hy,hyu,hyn⟩ := ((mem_closure_iff_frequently.mp (hc.dense_compl x)).and_eventually
    ((hu.eventually_mem hxu).and ha)).exists
  apply hyn
  change f y * g y = 1
  rw [hgf ⟨hyu,hy⟩]
  exact mul_one_div_cancel (he y ⟨hyu,hy⟩)

theorem zeroSet_closure_of_finite [IsManifold 𝓘(ℂ,E) ∞ X] [T1Space X] {S : Set X} (hd : 2 ≤ Module.finrank ℂ E)
    (h : (S ∩ {x | s.val x = 0}).Finite) :
    {x | s.val x = 0} = closure ({x | s.val x = 0} \ S) :=
  zeroSet_closure_of_codimTwo (.of_isDiscrete hd h.isDiscrete) h.isClosed

end LineCocycle

end ComplexGeometry
