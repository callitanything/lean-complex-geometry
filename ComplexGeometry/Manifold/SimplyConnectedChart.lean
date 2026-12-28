module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Simply connected open neighborhoods on a charted space
-/

public section

open Set TopologicalSpace

namespace ComplexGeometry

theorem exists_simplyConnected_open {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {U : Set B} (hU : IsOpen U) {b : B} (hb : b ∈ U) :
    ∃ V : Opens B, b ∈ V ∧ (V : Set B) ⊆ U ∧ SimplyConnectedSpace V := by
  let e := chartAt ℂ b
  let W : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hU
  have hbc : e b ∈ W := ⟨e.map_source (mem_chart_source ℂ b), by
    change e.symm (e b) ∈ U
    rw [e.left_inv (mem_chart_source ℂ b)]
    exact hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW (e b) hbc
  let Vset : Set B := e.symm '' Metric.ball (e b) r
  have hvopen : IsOpen Vset := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (hball.trans inter_subset_left)
  let V : Opens B := ⟨Vset, hvopen⟩
  have hbV : b ∈ V := by
    refine ⟨e b, Metric.mem_ball_self hr, ?_⟩
    exact e.left_inv (mem_chart_source ℂ b)
  have hVU : (V : Set B) ⊆ U := by
    rintro z ⟨w, hw, rfl⟩
    exact (hball hw).2
  let eV : Metric.ball (e b) r ≃ₜ V :=
    e.symm.homeomorphOfImageSubsetSource (hball.trans inter_subset_left) rfl
  let : ContractibleSpace (Metric.ball (e b) r) :=
    Metric.contractibleSpace_ball hr
  have hsim : SimplyConnectedSpace V := eV.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  exact ⟨V, hbV, hVU, hsim⟩

end ComplexGeometry
