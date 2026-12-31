module

public import ComplexGeometry.Divisor.Factorization.OpenPresentation

/-!
# Restriction of transversal discs centered in an open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : J → Type*}
  {L : ∀ j, LineCocycle E X (ι j)} {s : ∀ j, (L j).sections}
  {m : J → ℕ} {A : LineCocycle E X κ} {u : A.sections}

theorem orderAlong_congr_arc {c r : ℂ → X} (h : c =ᶠ[𝓝 0] r) :
    A.orderAlong u c = A.orderAlong u r := by
  rw [orderAlong,orderAlong,h.eq_of_nhds]
  exact curveOrderAt_congr (h.fun_comp _)

theorem exists_open_arc {U : Opens X} {c : ℂ → X}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) (h : c 0 ∈ U) :
    ∃ r : ℂ → U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ r 0 ∧ Subtype.val ∘ r =ᶠ[𝓝 0] c := by
  classical
  let r : ℂ → U := fun z ↦ if hz : c z ∈ U then ⟨c z,hz⟩ else ⟨c 0,h⟩
  have he : Subtype.val ∘ r =ᶠ[𝓝 0] c := by
    filter_upwards [hc.continuousAt.eventually (U.isOpen.eventually_mem h)] with z hz
    change c z ∈ U at hz
    simp [r,hz]
  exact ⟨r,(ContMDiffAt.subtypeVal_comp_iff U r _).mp (hc.congr_of_eventuallyEq he),he⟩

theorem HasTransverseArcs.toOpen (h : HasTransverseArcs L s) {U : Opens X}
    (hU : ∀ j x, (s j).val x = 0 → x ∈ U) :
    HasTransverseArcs (fun j ↦ (L j).restrict U) (fun j ↦ (L j).toOpen U (s j)) := by
  intro j
  obtain ⟨c,hc,hj,hn⟩ := h j
  have hx : (s j).val (c 0) = 0 := by
    by_contra he
    simpa [hj] using (orderAlong_eq_zero hc).mpr he
  obtain ⟨r,hr,he⟩ := exists_open_arc hc (hU j _ hx)
  refine ⟨r,hr,?_,?_⟩
  · exact (orderAlong_congr_arc (u := s j) he).trans hj
  · intro i hi
    change (s i).val ((Subtype.val ∘ r) 0) ≠ 0
    rw [he.eq_of_nhds]
    exact hn i hi

end LineCocycle

end ComplexGeometry
