module

public import ComplexGeometry.LineBundle.Growth.FramedBall
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A finite cover by the inner balls of framed coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Metric Module

variable {E X α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (L : LineCocycle E X α)

theorem exists_framedBall (x : X) :
    ∃ P : L.FramedBall (finrank ℂ E), P.param '' closedBall 0 P.radius ∈ 𝓝 x := by
  let e := chartAt E x
  let a := (finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let u (z : Fin (finrank ℂ E) → ℂ) := a z + e x
  let p := e.symm ∘ u
  have hx : x ∈ e.source := mem_chart_source E x
  have ht : u 0 ∈ e.target := by simpa [u] using e.map_source hx
  have hf (z) (hz : u z ∈ e.target) :
      ContMDiffAt 𝓘(ℂ, Fin (finrank ℂ E) → ℂ) 𝓘(ℂ,E) ∞ p z :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hz).comp z
      (contMDiffAt_iff_contDiffAt.mpr (a.contDiff.contDiffAt.add contDiffAt_const))
  have h0 : p 0 = x := by simpa [p, u] using e.left_inv hx
  have hmem : ∀ᶠ z in 𝓝 0, u z ∈ e.target ∧ p z ∈ L.domain (L.indexAt x) :=
    Filter.Eventually.and ((show Continuous u from a.continuous.add continuous_const).continuousAt
      (e.open_target.mem_nhds ht))
      ((hf 0 ht).continuousAt ((L.domain _).isOpen.mem_nhds (by rw [h0]; exact L.mem_domain x)))
  obtain ⟨R, hR, h⟩ := nhds_basis_closedBall.mem_iff.mp hmem
  have hr : 0 < R / 2 := half_pos hR
  have hh (z) (hz : z ∈ closedBall 0 (2 * (R / 2))) :=
    h (show z ∈ closedBall 0 R by rwa [show 2 * (R / 2) = R by ring] at hz)
  refine ⟨⟨L.indexAt x, R / 2, hr, p, fun z hz ↦ hf z (hh z hz).1,
    fun z hz ↦ (hh z hz).2⟩, ?_⟩
  let v (y : X) := a.symm (e y - e x)
  have hv : ContinuousAt v x :=
    a.symm.continuous.continuousAt.comp ((e.continuousAt hx).sub continuousAt_const)
  change p '' closedBall 0 (R / 2) ∈ 𝓝 x
  have hz : v x = 0 := by simp [v]
  filter_upwards [e.open_source.mem_nhds hx,
    hv (by rw [hz]; exact closedBall_mem_nhds _ hr : closedBall 0 (R / 2) ∈ 𝓝 (v x))] with y hy hy'
  exact ⟨v y, hy', by simp [p, u, v, e.left_inv hy]⟩

theorem exists_framedBall_cover [CompactSpace X] :
    ∃ (l : ℕ) (P : Fin l → L.FramedBall (finrank ℂ E)),
      ∀ x : X, ∃ i, x ∈ (P i).param '' closedBall 0 (P i).radius := by
  classical
  choose Q hQ using L.exists_framedBall
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x ↦ (Q x).param '' closedBall 0 (Q x).radius) (fun x _ ↦ hQ x)
  let e := Fintype.equivFin ↥s
  refine ⟨_, fun i ↦ Q (e.symm i).val, fun x ↦ ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨e ⟨y, hy⟩, by simpa using hx⟩

end ComplexGeometry.LineCocycle
