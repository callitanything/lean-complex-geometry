module

public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.LineBundle.Twist.Basic
public import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# Identity theorem and cancellation for holomorphic line bundles

A fixed frame on a connected neighborhood reduces unique continuation
to the existing identity theorem for functions (canonical degree zero).
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

theorem isOpen_nonzero (s : L.sections) : IsOpen {x | s.val x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let i := L.indexAt x
  have hi := L.mem_domain x
  have hc := ((L.mem_sections_iff.mp s.property) i).continuousOn.continuousAt
    ((L.domain i).isOpen.mem_nhds hi)
  have hn : L.coeff s.val i x ≠ 0 := by simpa [i] using hx
  filter_upwards [hc.eventually_ne hn, (L.domain i).isOpen.mem_nhds hi] with y hy hyi
  exact (L.coeff_eq_zero_iff s.val hyi).not.mp hy

theorem isClosed_equal (s t : L.sections) : IsClosed {x | s.val x = t.val x} := by
  have he : {x | s.val x = t.val x} = {x | (s - t).val x ≠ 0}ᶜ := by
    ext x
    simp [sub_eq_zero]
  rw [he]
  exact (isOpen_nonzero (s - t)).isClosed_compl

theorem eq_of_dense {s t : L.sections} {U : Set M} (hU : Dense U)
    (h : EqOn s.val t.val U) : s = t := by
  apply Subtype.ext
  funext x
  have hh : closure U ⊆ {x | s.val x = t.val x} := closure_minimal h (isClosed_equal s t)
  exact hh (hU.closure_eq ▸ mem_univ x)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem eq_zero_on_frame (s : L.sections) (i : ι) (U : Opens M)
    (hi : U ≤ L.domain i) [PreconnectedSpace U] {x : M}
    (hx : x ∈ U) (h : s.val =ᶠ[𝓝 x] 0) : EqOn s.val 0 U := by
  let u : U := ⟨x, hx⟩
  let r := canonicalPowerRestrict hi 0 (L.sectionCoeff i s)
  have hz : r.val =ᶠ[𝓝 u] 0 := by
    have hh := h.comp_tendsto (continuous_subtypeVal.continuousAt.tendsto : Filter.Tendsto Subtype.val (𝓝 u) (𝓝 x))
    filter_upwards [hh] with y hy
    change s.val y.val = 0 at hy
    change L.coeff s.val i y.val = 0
    simp [coeff, hy]
  have hr := canonicalPower_eq_zero_of_eventuallyEq r.property hz
  intro y hy
  have hv := congrFun hr (⟨y, hy⟩ : U)
  change L.coeff s.val i y = 0 at hv
  exact (L.coeff_eq_zero_iff s.val (hi hy)).mp hv

theorem isClosed_locallyZero (s : L.sections) :
    IsClosed {x | s.val =ᶠ[𝓝 x] 0} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  let i := L.indexAt x
  let S : Set M := connectedComponentIn (L.domain i) x
  have ho : IsOpen S := (L.domain i).isOpen.connectedComponentIn
  have hxS : x ∈ S := mem_connectedComponentIn (L.mem_domain x)
  let U : Opens M := ⟨S, ho⟩
  have hi : U ≤ L.domain i := connectedComponentIn_subset _ _
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  filter_upwards [ho.mem_nhds hxS] with y hy hyzero
  have he := eq_zero_on_frame s i U hi hy hyzero
  apply hx
  filter_upwards [ho.mem_nhds hxS] with z hz
  exact he hz

variable [PreconnectedSpace M]

theorem eq_zero_of_eventuallyEq {s : L.sections} {x : M}
    (h : s.val =ᶠ[𝓝 x] 0) : s = 0 := by
  let Z : Set M := {x | s.val =ᶠ[𝓝 x] 0}
  have ho : IsOpen Z := by
    have he : Z = interior {x | s.val x = 0} := by
      ext x
      exact mem_interior_iff_mem_nhds.symm
    rw [he]
    exact isOpen_interior
  have hc : IsClosed Z := isClosed_locallyZero s
  have hall : Z = univ := (show IsClopen Z from ⟨hc, ho⟩).eq_univ ⟨x, h⟩
  apply Subtype.ext
  funext y
  have hy : y ∈ Z := hall.symm ▸ mem_univ y
  exact Filter.EventuallyEq.eq_of_nhds hy

theorem dense_nonzero {s : L.sections} (hs : s ≠ 0) : Dense {x | s.val x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x, hx⟩
  by_contra hn
  apply hs
  apply eq_zero_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  by_contra hne
  exact hn ⟨y, hy, hne⟩

theorem Hom.mapSections_injective {a : L.Hom K} (ha : a ≠ 0) :
    Injective a.mapSections := by
  intro s t he
  apply eq_of_dense (dense_nonzero (s := a) ha)
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  change a.val x * s.val x = a.val x * t.val x at hh
  exact mul_left_cancel₀ hx hh

theorem tensorSections_injective (K : LineCocycle E M κ) {s : L.sections} (hs : s ≠ 0) :
    Injective (L.tensorSections K s) := by
  intro u v he
  apply eq_of_dense (dense_nonzero hs)
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  change s.val x * u.val x = s.val x * v.val x at hh
  exact mul_left_cancel₀ hx hh

end ComplexGeometry.LineCocycle
