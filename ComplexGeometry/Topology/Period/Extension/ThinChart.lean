module

import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import ComplexGeometry.Topology.Homotopy.SimplyConnectedProduct
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Local simple connectivity off a coordinate subspace of real codimension at least three
-/

public section

open Function Set Filter TopologicalSpace Module
open scoped Topology

namespace ComplexGeometry

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem punctured_ball (r : ℝ) (hr : 0 < r) (hd : 3 ≤ finrank ℝ E) :
    IsSimplyConnected (Metric.ball (0 : E) r \ {0}) := by
  let b : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall 0 r
  have hb : Topology.IsOpenEmbedding b := b.isOpenEmbedding (by simp [b])
  have ht : b '' (Set.univ : Set E) = Metric.ball 0 r := by
    simpa [b, OpenPartialHomeomorph.univBall_target _ hr] using b.image_source_eq_target
  have hi : b '' ({0}ᶜ : Set E) = Metric.ball 0 r \ {0} := by
    have heq : ({0}ᶜ : Set E) = Set.univ \ {0} := by ext z; simp
    rw [heq]
    rw [Set.image_sdiff hb.injective, ht]
    simp [b]
  rw [← hi, hb.isEmbedding.isSimplyConnected_image]
  exact simplyConnectedSpace_punctured_real hd

theorem exists_simplyConnected_trace {U : Set X} {x : X} (hx : x ∉ U)
    (e : OpenPartialHomeomorph X (E × F))
    (he : x ∈ e.source) (hu : ∀ y ∈ e.source, y ∈ U ↔ (e y).1 ≠ 0)
    (hd : 3 ≤ finrank ℝ E) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      SimplyConnectedSpace ((Subtype.val : U → X) ⁻¹' W) := by
  have hz : (e x).1 = 0 := by
    by_contra h
    exact hx ((hu x he).mpr h)
  have hen : e x ∈ e.target := e.map_source he
  have hn : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) := by
    apply inter_mem (e.open_target.mem_nhds hen)
    apply (e.symm.continuousAt hen).preimage_mem_nhds
    simpa [e.left_inv he] using hv
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let A : Set E := Metric.ball 0 r
  let B : Set F := Metric.ball (e x).2 r
  have hab : A ×ˢ B ⊆ e.target ∩ e.symm ⁻¹' V := by
    have hball : A ×ˢ B = Metric.ball (e x) r := by
      rw [← ball_prod_same]
      simp [A, B, hz]
    rw [hball]
    exact hsub
  let W : Set X := e.source ∩ e ⁻¹' (A ×ˢ B)
  have hW : IsOpen W := e.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hxW : x ∈ W := by
    simp [W, A, B, he, hz, hr]
  have hWV : W ⊆ V := by
    intro y hy
    have hy' := hab hy.2
    simpa [e.left_inv hy.1] using hy'.2
  let S : Set (E × F) := (A \ {0}) ×ˢ B
  have hS : SimplyConnectedSpace S := by
    have : SimplyConnectedSpace ↥(A \ {0}) := punctured_ball r hr hd
    have : ContractibleSpace B := (convex_ball (e x).2 r).contractibleSpace
      ⟨(e x).2, Metric.mem_ball_self hr⟩
    have : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible B
    have : SimplyConnectedSpace (↥(A \ {0}) × B) := simplyConnectedSpace_prod _ _
    exact (Homeomorph.Set.prod (A \ {0}) B).toHomotopyEquiv.simplyConnectedSpace
  refine ⟨W, hW, hxW, hWV, ?_⟩
  let H : ((Subtype.val : U → X) ⁻¹' W) ≃ₜ S := {
    toFun := fun z => ⟨e z.1.1, by
      have hw : z.1.1 ∈ W := z.2
      exact ⟨⟨hw.2.1, by simpa using (hu z.1.1 hw.1).mp z.1.2⟩, hw.2.2⟩⟩
    invFun := fun z => ⟨⟨e.symm z.1, by
      have ht : z.1 ∈ e.target := (hab ⟨z.2.1.1, z.2.2⟩).1
      have hs := e.map_target ht
      apply (hu _ hs).mpr
      simpa [e.right_inv ht] using z.2.1.2⟩, by
      have ht : z.1 ∈ e.target := (hab ⟨z.2.1.1, z.2.2⟩).1
      exact ⟨e.map_target ht, by simpa [e.right_inv ht] using ⟨z.2.1.1, z.2.2⟩⟩⟩
    left_inv := by intro z; apply Subtype.ext; apply Subtype.ext; exact e.left_inv z.2.1
    right_inv := by intro z; apply Subtype.ext; exact e.right_inv (hab ⟨z.2.1.1, z.2.2⟩).1
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      have hc : Continuous (fun z : ((Subtype.val : U → X) ⁻¹' W) => (z.1 : X)) :=
        continuous_subtypeVal.comp continuous_subtypeVal
      exact (e.continuousAt z.2.1).comp (x := z) hc.continuousAt
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (e.symm.continuousAt (hab ⟨z.2.1.1, z.2.2⟩).1).comp continuous_subtypeVal.continuousAt
  }
  exact H.toHomotopyEquiv.simplyConnectedSpace

end ComplexGeometry
