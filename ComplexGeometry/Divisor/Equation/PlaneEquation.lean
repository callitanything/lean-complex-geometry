module

public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
import ComplexGeometry.LineBundle.Section.AssociatedSections
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Chart.ChartFunctions
import ComplexGeometry.Manifold.Embedding.SliceCoordinates

/-!
# Local equations of a section in a plane parametrization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {s : L.sections}
  {x : X} {φ : ℂ × ℂ → X} {p : ℂ × ℂ} {F : ℂ × ℂ → ℂ}

/-- A plane equation representing the given section up to a
holomorphic unit, with the parametrization running from the plane
to the surface. -/
structure IsPlaneEquation (s : L.sections) (φ : ℂ × ℂ → X) (F : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : Prop where
  chart : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ p
  equation : LocallyAssociatedAt (ℂ × ℂ) (L.coeff s.val (L.indexAt (φ p)) ∘ φ) F p

namespace IsPlaneEquation

theorem of_coeff (s : L.sections)
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ p) :
    IsPlaneEquation s φ (L.coeff s.val (L.indexAt (φ p)) ∘ φ) p :=
  ⟨h,.refl _ _⟩

theorem analytic (h : IsPlaneEquation s φ F p) : AnalyticAt ℂ F p := by
  have ha := (L.mem_sections_iff_at_index.mp s.property (φ p)).comp p h.chart.contMDiffAt
  obtain ⟨U,hu,_,he⟩ := h.equation
  have hf : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ F p :=
    (hu.mul ha).congr_of_eventuallyEq he
  exact (analyticAt_symm_chart_iff p (mem_chart_source (ℂ × ℂ) p)).mpr hf

theorem zero_iff (h : IsPlaneEquation s φ F p) : F p = 0 ↔ s.val (φ p) = 0 := by
  have he := h.equation.ne_zero_iff
  rw [comp_apply,L.coeff_indexAt] at he
  exact not_iff_not.mp he.symm

theorem precomp (h : IsPlaneEquation s φ F p) {v : ℂ × ℂ → ℂ × ℂ} {q : ℂ × ℂ}
    (hv : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ v q) (he : v q = p) :
    IsPlaneEquation s (φ ∘ v) (F ∘ v) q := by
  subst p
  exact ⟨hv.comp 𝓘(ℂ,E) X h.chart,h.equation.comp hv.contMDiffAt rfl⟩

theorem eventually (h : IsPlaneEquation s φ F p) :
    ∀ᶠ q in 𝓝 p, IsPlaneEquation s φ F q := by
  obtain ⟨U,hU,hn,he⟩ := h.equation
  have ha := h.chart.contMDiffAt.continuousAt.eventually
    ((L.domain _).isOpen.mem_nhds (L.mem_domain (φ p)))
  filter_upwards [eventually_isLocalDiffeomorphAt h.chart,ha,eventually_contMDiffAt_scalar hU,
    hU.continuousAt.eventually_ne hn,eventually_eventually_nhds.mpr he]
    with q hφ hq hu hne he'
  have hc := (locallyAssociatedAt_coeff L s.val (L.mem_domain (φ q)) hq).comp hφ.contMDiffAt rfl
  exact ⟨hφ,hc.trans ⟨U,hu,hne,he'⟩⟩

theorem support_iff (h : IsPlaneEquation s φ F p) :
    ∀ᶠ q in 𝓝 p, s.val (φ q) = 0 ↔ F q = 0 :=
  h.eventually.mono fun _ hq ↦ hq.zero_iff.symm

theorem hasSmoothSupportAt (h : IsPlaneEquation s φ F p)
    (hz : ∀ᶠ q in 𝓝 p, F q = 0 ↔ q.2 = 0) :
    HasSmoothSupportAt s (φ p) := by
  intro _
  refine ⟨h.chart.localInverse,h.chart.localInverse_mem_source,?_⟩
  have ht := h.chart.continuousAt_localInverse.tendsto
  rw [h.chart.localInverse_left_inv h.chart.localInverse_mem_target] at ht
  filter_upwards [ht.eventually h.support_iff,ht.eventually hz,
    h.chart.localInverse_eventuallyEq_right] with y hy hq hφ
  rw [show φ (h.chart.localInverse y) = y from hφ] at hy
  exact hy.trans hq

end IsPlaneEquation

end LineCocycle

end ComplexGeometry
