module

public import ComplexGeometry.Divisor.Weight.WeightedOrder
import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Section.ScalarSection

/-!
# A presentation with one factor
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {s : L.sections}

theorem presents_single (s : L.sections) :
    Presents (fun _ : Unit ↦ L) (fun _ ↦ s) (fun _ ↦ 1) s := by
  let e : (weightedTensor (fun _ : Unit ↦ L) (fun _ ↦ 1)).Iso L :=
    isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      simp [weightedTensor])
  refine ⟨e, ?_⟩
  apply Subtype.ext
  funext x
  change 1 * (∏ _ : Unit, s.val x ^ 1) = s.val x
  simp

theorem hasTransverseArcs_single {c : ℂ → M}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) (hs : L.orderAlong s c = 1) :
    HasTransverseArcs (fun _ : Unit ↦ L) (fun _ ↦ s) := by
  intro j
  exact ⟨c, hc, hs, fun i hi ↦ (hi (Subsingleton.elim _ _)).elim⟩

theorem hasTransverseArcs_scalar {T : HolomorphicFunction E M} {c : ℂ → M}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (hT : ∀ᶠ z in 𝓝 (0 : ℂ), T (c z) = z) :
    HasTransverseArcs (fun _ : Unit ↦ trivial E M) (fun _ ↦ scalarSection T) := by
  apply hasTransverseArcs_single hc
  change curveOrderAt (fun z : ℂ ↦ 1 * T (c z)) 0 = 1
  simp only [one_mul]
  rw [curveOrderAt_congr hT]
  have he : curveParameter (0 : ℂ) = id := by
    funext z
    simp [curveParameter, chartAt_self_eq]
  change curveOrderAt (id : ℂ → ℂ) 0 = 1
  rw [← he, curveOrderAt_curveParameter]

end ComplexGeometry.LineCocycle
