module

public import ComplexGeometry.Divisor.Factorization.FactorCover
public import ComplexGeometry.Divisor.Weight.WeightedOrder
import ComplexGeometry.LineBundle.Section.AssociatedSections
import ComplexGeometry.Manifold.Open.LocalOpenTarget

/-!
# Transverse arcs after shrinking the covered open

Use an arc near a center carrying the required mark. Every other
marked equation stays nonzero at the origin of the chosen arc.
-/

public section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FactorCover

variable {E M ι I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {T : M → ℂ} {s : L.sections} {U : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [Fintype I] (C : FactorCover T s U I)

theorem orderAlong_component (w : C.weights) {c : ℂ → U} {i : I}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (hi : (c 0).val ∈ (C.patch i).domain) :
    (C.line w).orderAlong (C.component w) c =
      analyticOrderAt ((C.patch i).equation w.val ∘ Subtype.val ∘ c) 0 := by
  rw [orderAlong_eq_of_mem_domain (C.component w) hc hi]
  apply analyticOrderAt_congr
  have hcM : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ (Subtype.val ∘ c) 0 :=
    (contMDiff_subtypeVal (c 0)).comp 0 hc
  have hn : ∀ᶠ z in 𝓝 0, (c z).val ∈ (C.patch i).domain :=
    hcM.continuousAt.tendsto.eventually ((C.patch i).domain.isOpen.mem_nhds hi)
  filter_upwards [hn] with z hz
  exact C.coeff_component w hz

theorem hasTransverseArcs : HasTransverseArcs C.line C.component := by
  intro w
  obtain ⟨i, j, hw⟩ := C.mem_weights.mp w.property
  have hD := (C.patch i).domain.isOpen.mem_nhds (C.patch i).mem_domain
  have hU := U.isOpen.mem_nhds (C.center_mem i)
  have hDU : ∀ᶠ y in 𝓝 (C.patch i).center, y ∈ (C.patch i).domain ∧ y ∈ U :=
    inter_mem hD hU
  obtain ⟨y, ⟨hother, c, hc0, hc, hord⟩, hyD, hyU⟩ :=
    ((C.patch i).transverse j |>.and_eventually hDU).exists
  obtain ⟨c', hc', he⟩ := exists_contMDiffAt_to_open (U := U) hc (by simpa [hc0] using hyU)
  have hc0' : (c' 0).val = y := by
    have hh := he.self_of_nhds
    exact hh.trans hc0
  have hi : (c' 0).val ∈ (C.patch i).domain := by simpa [hc0'] using hyD
  refine ⟨c', hc', ?_, ?_⟩
  · rw [C.orderAlong_component w hc' hi]
    have heq : ((C.patch i).equation w.val ∘ Subtype.val ∘ c') =ᶠ[𝓝 (0 : ℂ)]
        (markedEquation (C.patch i).factors (C.patch i).m (C.patch i).a
          ((C.patch i).m j, (C.patch i).a j) ∘ c) := by
      filter_upwards [he] with z hz
      change (c' z).val = c z at hz
      change (C.patch i).equation w.val (c' z).val = _
      rw [hz, ← hw]
      rfl
    rw [analyticOrderAt_congr heq]
    exact hord
  · intro u hu
    have hne : u.val ≠ (C.patch i).weight j := by
      intro heq
      apply hu
      apply Subtype.ext
      exact heq.trans hw
    have hmark := hother u.val hne
    intro hzero
    have hcoeff := ((C.line u).coeff_eq_zero_iff (C.component u).val hi).mpr hzero
    rw [C.coeff_component u hi, hc0'] at hcoeff
    exact hmark hcoeff

end ComplexGeometry.LineCocycle.FactorCover
