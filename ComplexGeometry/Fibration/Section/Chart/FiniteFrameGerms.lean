module

public import ComplexGeometry.LineBundle.Section.Restriction
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Simultaneous coefficient germs along a finite fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] (L : LineCocycle E M ι)

/-- Give one arbitrary scalar germ in a prescribed frame at each
point of a finite set. The resulting function need only have the
specified behavior near that set. -/
theorem exists_coeff_germs [T2Space M] {Z : Set M} (h : Z.Finite)
    (g : Z → M → ℂ) :
    ∃ f : M → ℂ, ∀ i : Z, L.coeff f (L.indexAt i.val) =ᶠ[𝓝 i.val] g i := by
  classical
  obtain ⟨W,hw,hdis⟩ := h.t2_separation
  let F (i : Z) (x : M) := g i x / L.factor (L.indexAt x) (L.indexAt i.val) x
  let f (x : M) := if h : ∃ i : Z, x ∈ W i.val then F h.choose x else 0
  refine ⟨f, fun i ↦ ?_⟩
  filter_upwards [(hw i.val).2.mem_nhds (hw i.val).1,
    (L.domain (L.indexAt i.val)).isOpen.mem_nhds (L.mem_domain i.val)] with x hx hx'
  have hm : ∃ k : Z, x ∈ W k.val := ⟨i,hx⟩
  have he : hm.choose = i := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hdis hm.choose.property i.property hn) hm.choose_spec hx
  rw [coeff, show f x = F i x by simp only [f, dite_eq_left hm, he]]
  exact mul_div_cancel₀ _ (L.factor_ne_zero (L.mem_domain x) hx')

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem isOpen_regular_coeff (f : M → ℂ) :
    IsOpen {x | ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (L.coeff f (L.indexAt x)) x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [eventually_contMDiffAt_scalar hx,
    (L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy hxy
  have hd := L.mem_domain y
  have ho := ((L.domain (L.indexAt x)).isOpen.inter (L.domain (L.indexAt y)).isOpen).mem_nhds
    (show y ∈ (L.domain (L.indexAt x) : Set M) ∩ L.domain (L.indexAt y) from ⟨hxy,hd⟩)
  apply (((L.regular _ _ y ⟨hxy,hd⟩).contMDiffAt ho).mul hy).congr_of_eventuallyEq
  filter_upwards [ho] with z hz
  exact L.coeff_change f hz.1 hz.2

variable {B : Type*} [TopologicalSpace B] {q : M → B} {b : B}

/-- A closed projection permits a common base neighborhood even
without local compactness of the base. -/
theorem exists_sectionsOn_of_regular_along_fiber (hq : Continuous q) (hc : IsClosedMap q)
    (f : M → ℂ) (hr : ∀ x, q x = b → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (L.coeff f (L.indexAt x)) x) :
    ∃ U : Opens B, b ∈ U ∧ f ∘ Subtype.val ∈ L.sectionsOn (fiberTube hq U) := by
  let V := {x | ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (L.coeff f (L.indexAt x)) x}
  let U : Opens B := ⟨(q '' Vᶜ)ᶜ,(hc _ (L.isOpen_regular_coeff f).isClosed_compl).isOpen_compl⟩
  refine ⟨U,fun ⟨x,hx,he⟩ ↦ hx (hr x he),?_⟩
  apply (L.restrict (fiberTube hq U)).mem_sections_iff_at_index.mpr
  intro y
  have hy : y.val ∈ V := by
    by_contra hn
    exact y.property ⟨y.val,hn,rfl⟩
  exact (contMDiffAt_subtype_iff (f := L.coeff f (L.indexAt y.val)) (x := y)).mpr hy

theorem exists_sectionsOn_of_finite_germs [T2Space M] (hq : Continuous q) (hc : IsClosedMap q)
    (hf : (q ⁻¹' {b}).Finite) (g : ↥(q ⁻¹' {b}) → M → ℂ)
    (hg : ∀ i, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) i.val) :
    ∃ (U : Opens B) (_ : b ∈ U) (f : M → ℂ),
      f ∘ Subtype.val ∈ L.sectionsOn (fiberTube hq U) ∧
      ∀ i : ↥(q ⁻¹' {b}), L.coeff f (L.indexAt i.val) =ᶠ[𝓝 i.val] g i := by
  obtain ⟨f,he⟩ := L.exists_coeff_germs hf g
  obtain ⟨U,hb,hU⟩ := L.exists_sectionsOn_of_regular_along_fiber hq hc f fun x hx ↦
    (hg ⟨x,hx⟩).congr_of_eventuallyEq (he ⟨x,hx⟩)
  exact ⟨U,hb,f,hU,he⟩

end LineCocycle

end ComplexGeometry
