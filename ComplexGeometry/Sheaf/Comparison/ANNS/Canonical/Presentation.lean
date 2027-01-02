module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterIII.BundleOpenSections
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Coordinate descriptions of holomorphic sections
-/

@[expose] public section

open scoped ContDiff Manifold Topology
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite Filter
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} {e : E ≃L[ℂ] (Fin n → ℂ)} {ι : Type*}
variable {r : ℕ} {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) V)]
set_option maxHeartbeats 900000
structure PresentationMatch (L : LineCocycle E M ι)
    (P : HolBundle.Presentation (coordinateAtlas E M e) V r) where
  slot : Fin r
  uniq : ∀ i, i = slot
  index : ι → P.I
  source : ∀ (i : ι) {x}, x ∈ L.domain i → x ∈ P.U (index i)
  factor : ∀ (i j : ι) {x} (_ : x ∈ L.domain i) (_ : x ∈ L.domain j) (v : V x),
    P.read (index j) x v slot = L.factor i j x * P.read (index i) x v slot

namespace PresentationMatch
variable {L : LineCocycle E M ι} {P : HolBundle.Presentation (coordinateAtlas E M e) V r}
variable (C : PresentationMatch L P) {U : Opens M}
def value (f : ∀ y : U, V y.val) (z : U) : ℂ := P.read (C.index (L.indexAt z.val)) z.val (f z) C.slot

theorem chart_value (f : ∀ y : U, V y.val) (i : ι) (z : U) (hz : z.val ∈ L.domain i) :
    P.read (C.index i) z.val (f z) C.slot = (L.restrict U).coeff (C.value f) i z :=
  C.factor _ _ (L.mem_domain z.val) hz (f z)
theorem isSection_iff (f : ∀ y : U, V y.val) :
    P.IsSection U f ↔ C.value f ∈ L.sectionsOn U := by
  rw [P.section_iff, LineCocycle.sectionsOn, LineCocycle.mem_sections_iff_at_index]
  constructor
  · intro hf x
    have h := (P.good_iff (C.source _ (L.mem_domain x.val))).mp (hf _ x.property)
    have hp := (good_iff E M e _ x.val).mp ((Atlas.good_pi.mp h) C.slot)
    apply ((contMDiffAt_subtype_iff (x := x)).mpr hp).congr_of_eventuallyEq
    filter_upwards [(L.domain (L.indexAt x.val)).isOpen.preimage continuous_subtypeVal |>.mem_nhds
      (show x.val ∈ L.domain (L.indexAt x.val) from L.mem_domain _)] with z hz
    rw [HolBundle.Presentation.extend_eq]
    exact (C.chart_value f _ z hz).symm
  · intro h x hx
    apply (P.good_iff (C.source _ (L.mem_domain x))).mpr
    apply Atlas.good_pi.mpr
    intro j
    rw [C.uniq j]
    apply (good_iff E M e _ _).mpr
    apply (contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : U))).mp
    apply (h ⟨x,hx⟩).congr_of_eventuallyEq
    filter_upwards [(L.domain (L.indexAt x)).isOpen.preimage continuous_subtypeVal |>.mem_nhds
      (show x ∈ L.domain (L.indexAt x) from L.mem_domain _)] with z hz
    rw [HolBundle.Presentation.extend_eq]
    exact C.chart_value f _ z hz
end PresentationMatch

end ComplexGeometry.ANNSComparison
