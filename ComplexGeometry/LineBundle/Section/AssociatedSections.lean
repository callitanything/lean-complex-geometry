module

public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociationRegular
import ComplexGeometry.Divisor.Equation.LocalDivisibility

/-!
# Comparing sections by their local equations

A comparison up to units in any pair of frames yields an isomorphism
of the two lines carrying one section to the other, provided the first
section has dense nonvanishing locus.
-/

public section

open Filter Set
open scoped Topology ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {A : LineCocycle E M κ}
  {s : L.sections} {u : A.sections} {x : M} {i j : ι}

theorem locallyAssociatedAt_coeff (L : LineCocycle E M ι) (v : M → ℂ)
    (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    LocallyAssociatedAt E (L.coeff v i) (L.coeff v j) x := by
  have hreg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.factor i j) x :=
    (L.regular i j x ⟨hi, hj⟩).contMDiffAt
      (((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds ⟨hi, hj⟩)
  refine ⟨L.factor i j, hreg, L.factor_ne_zero hi hj, ?_⟩
  filter_upwards [(L.domain i).isOpen.mem_nhds hi, (L.domain j).isOpen.mem_nhds hj] with y hyi hyj
  exact L.coeff_change v hyi hyj

theorem orderAlong_eq_of_mem_domain (s : L.sections) {c : ℂ → M}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) (hi : c 0 ∈ L.domain i) :
    L.orderAlong s c = analyticOrderAt (L.coeff s.val i ∘ c) 0 := by
  let j := L.indexAt (c 0)
  have hassoc := locallyAssociatedAt_coeff L s.val (L.mem_domain (c 0)) hi
  obtain ⟨a, ha, hane, he⟩ := hassoc
  have ha' := ha.comp 0 hc
  have hs' := ((L.mem_sections_iff_at_index.mp s.property) (c 0)).comp 0 hc
  have he' := hc.continuousAt.eventually he
  have hh : (L.coeff s.val i ∘ c) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ (a ∘ c) z * (L.coeff s.val j ∘ c) z) := he'
  have hz : curveOrderAt (a ∘ c) 0 = 0 := (curveOrderAt_eq_zero ha').mpr hane
  change curveOrderAt (L.coeff s.val j ∘ c) 0 = _
  rw [← curveOrderAt_model, curveOrderAt_congr hh, curveOrderAt_mul ha' hs', hz, zero_add]

private theorem divides_of_associated (hs : Dense {x | s.val x ≠ 0})
    (h : ∀ x, LocallyAssociatedAt E (L.coeff s.val (L.indexAt x))
      (A.coeff u.val (A.indexAt x)) x) : DividesSection s u := by
  apply dividesSection_of_local hs
  intro x
  obtain ⟨g,hg,_,he⟩ := h x
  refine ⟨g, ?_, he⟩
  let i := L.indexAt x
  let j := A.indexAt x
  let V : Set M := (L.domain i) ∩ (A.domain j)
  have hV : IsOpen V := (L.domain i).isOpen.inter (A.domain j).isOpen
  have hx : x ∈ V := ⟨L.mem_domain x,A.mem_domain x⟩
  apply LocallyAssociatedAt.eventually_regular_multiplier hV hx ?_ ?_ hg he
  · intro y hy
    apply ((mem_closure_iff_frequently.mp (hs y)).and_eventually
      ((L.domain i).isOpen.mem_nhds hy.1)).mono
    intro z hz
    exact (L.coeff_eq_zero_iff s.val hz.2).not.mpr hz.1
  · intro y hy
    exact (locallyAssociatedAt_coeff L s.val hy.1 (L.mem_domain y)).trans
      ((h y).trans (locallyAssociatedAt_coeff A u.val (A.mem_domain y) hy.2))

theorem exists_iso_of_associated (hs : Dense {x | s.val x ≠ 0})
    (h : ∀ x, ∃ i j, x ∈ L.domain i ∧ x ∈ A.domain j ∧
      LocallyAssociatedAt E (L.coeff s.val i) (A.coeff u.val j) x) :
    ∃ e : L.Iso A, e.sectionsEquiv s = u := by
  have hx : ∀ x, LocallyAssociatedAt E (L.coeff s.val (L.indexAt x))
      (A.coeff u.val (A.indexAt x)) x := by
    intro x
    obtain ⟨i, j, hi, hj, hij⟩ := h x
    exact (locallyAssociatedAt_coeff L s.val (L.mem_domain x) hi).trans
      (hij.trans (locallyAssociatedAt_coeff A u.val (A.mem_domain x) hj).symm)
  have hu : Dense {x | u.val x ≠ 0} := by
    have he : {x | u.val x ≠ 0} = {x | s.val x ≠ 0} := by
      ext x
      have hh := (hx x).ne_zero_iff
      simpa only [L.coeff_indexAt, A.coeff_indexAt, mem_ofPred_eq] using hh.symm
    rw [he]
    exact hs
  have hsu : DividesSection s u := divides_of_associated hs hx
  have hus : DividesSection u s := divides_of_associated hu (fun x ↦ (hx x).symm)
  exact hsu.exists_iso hus hs

end ComplexGeometry.LineCocycle
