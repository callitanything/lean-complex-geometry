module

import ComplexGeometry.Manifold.Meromorphic.FractionIdentity
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The meromorphic quotient of sections of one line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms MeromorphicFunction

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem coeff_germ_ne_zero_of_dense (ht : Dense {y | t.val y ≠ 0}) (hi : x ∈ L.domain i)
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (L.coeff t.val i) x) : ofFun h ≠ 0 := by
  intro he
  obtain ⟨y, hne, hy, hz⟩ := ((mem_closure_iff_frequently.mp (ht x)).and_eventually
    ((show ∀ᶠ y in 𝓝 x, y ∈ L.domain i from (L.domain i).isOpen.mem_nhds hi).and
      ((ofFun_eq_zero_iff h).mp he))).exists
  exact hne ((L.coeff_eq_zero_iff t.val hy).mp hz)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem sectionGerm_ne_zero_of_dense (ht : Dense {y | t.val y ≠ 0}) (x : M) :
    sectionGerm t x ≠ 0 :=
  coeff_germ_ne_zero_of_dense ht (L.mem_domain x) _

variable (s t) (ht : Dense {y | t.val y ≠ 0})

include ht in
theorem representsAt_quotient_coeff (hi : x ∈ L.domain i) :
    RepresentsAt E (fun y ↦ toFraction E y (sectionGerm s y) / toFraction E y (sectionGerm t y))
      (L.coeff s.val i) (L.coeff t.val i) x := by
  have h : RepresentsAt E (fun y ↦ toFraction E y (sectionGerm s y) /
      toFraction E y (sectionGerm t y)) (L.coeff s.val (L.indexAt x))
      (L.coeff t.val (L.indexAt x)) x :=
    ⟨L.mem_sections_iff_at_index.mp s.property x, L.mem_sections_iff_at_index.mp t.property x,
      sectionGerm_ne_zero_of_dense ht x, rfl⟩
  have hu := (L.domain i).isOpen.mem_nhds hi
  have hs := (L.mem_sections_iff.mp s.property i x hi).contMDiffAt hu
  have hv := (L.mem_sections_iff.mp t.property i x hi).contMDiffAt hu
  apply (h.iff_cross hs hv (coeff_germ_ne_zero_of_dense ht hi hv)).mpr
  filter_upwards [hu, (L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy hy'
  rw [Pi.mul_apply, Pi.mul_apply, L.coeff_change s.val hy' hy, L.coeff_change t.val hy' hy]
  ring

/-- The preferred frames cancel in the quotient. -/
def meromorphicQuotient : meromorphicFunctions E M :=
  ⟨fun y ↦ toFraction E y (sectionGerm s y) / toFraction E y (sectionGerm t y), by
    intro x
    refine ⟨L.coeff s.val (L.indexAt x), L.coeff t.val (L.indexAt x), ?_⟩
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    exact representsAt_quotient_coeff s t ht hy⟩

theorem meromorphicQuotient_apply (x : M) :
    (meromorphicQuotient s t ht).val x =
      toFraction E x (sectionGerm s x) / toFraction E x (sectionGerm t x) := rfl

end LineCocycle

end ComplexGeometry
