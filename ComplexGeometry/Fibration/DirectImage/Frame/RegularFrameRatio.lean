module

import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter
import ComplexGeometry.Divisor.Factorization.SinglePresentation
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
import ComplexGeometry.Divisor.Weight.WeightedFrame

/-!
# Reading a ratio directly from a frame and a regular point

Only one regular point on this fiber is used. The explicit transverse
arc provides the missing local test for the one-component presentation.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B M E F : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} {U : Opens B} {x : M}
  {ι : Type*} {L : LineCocycle E M ι} {u : L.sections}

include e in
theorem hasProportionalFiberAt_of_frame_power
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source) (hx : p x = b)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    {t : HolomorphicFunction ℂ U} (ht : ∀ z : U, t z = curveParameter b z.val)
    {w : L.sectionsOn (fiberTube hp.continuous U)} (hw : ∀ y, w.val y ≠ 0) (n : ℕ)
    (hu : L.toOpen (fiberTube hp.continuous U) u =
      (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ n) • w) :
    HasProportionalFiberAt hp u b (n : ℚ) := by
  obtain ⟨c, hc0, hc, hparam⟩ := exists_transverse_parameter_arc e hp hb hx hd
  let V := fiberTube hp.continuous U
  let T : HolomorphicFunction E V := holomorphicPullback (contMDiff_tubeProjection hp U) t
  have hTc : ∀ᶠ z in 𝓝 (0 : ℂ), T (c z) = z := by
    filter_upwards [hparam] with z hz
    change t (tubeProjection hp.continuous U (c z)) = z
    rw [ht]
    exact hz
  let R : Unit → LineCocycle E V Unit := fun _ ↦ trivial E V
  let s : ∀ j, (R j).sections := fun _ ↦ scalarSection T
  have hT : Presents R s (fun _ ↦ 1) (scalarSection T) := presents_single _
  have htrans : HasTransverseArcs R s := hasTransverseArcs_scalar hc hTc
  have hw' : Presents R s (fun _ ↦ n) (L.toOpen V u) := by
    rw [hu]
    simpa using hT.pow_smul_frame hw n
  right
  refine ⟨U, hb, hU, t, ht, Unit, inferInstance, inferInstance, fun _ ↦ Unit,
    R, s, (fun _ ↦ 1), (fun _ ↦ n), hT, hw', htrans, ?_, ?_⟩
  · intro j
    exact Nat.zero_lt_one
  · intro j
    simp

end ComplexGeometry.LineCocycle
