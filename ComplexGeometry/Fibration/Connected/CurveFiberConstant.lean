module

import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Manifold.Submersion.Kernel
import ComplexGeometry.Fibration.RegularFiber.Basic
import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Holomorphic functions on tubes of compact connected fibers

Use the compact manifold theorem at regular values. Openness and
continuity then compare the values at any two points of a singular
fiber, even if no smooth chart is available on the fiber itself.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U : Set B} {f : M → ℂ}

include e hp

theorem eq_of_compact_regularFiber {b : B}
    (hreg : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsCompact (p ⁻¹' {b})) (hconn : IsPreconnected (p ⁻¹' {b}))
    (hb : b ∈ U) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (p ⁻¹' U))
    {x y : M} (hx : p x = b) (hy : p y = b) : f x = f y := by
  let A := regularFiberAtlas e hp b hreg
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp hc
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := isPreconnected_iff_preconnectedSpace.mp hconn
  have hopen : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
  have hcomp : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : ↥(p ⁻¹' {b}) → M)) := by
    intro z
    have hz : z.val ∈ p ⁻¹' U := by
      change p z.val ∈ U
      rw [z.property]
      exact hb
    exact ((hf z.val hz).contMDiffAt (hopen.mem_nhds hz)).comp z (A.contMDiff_val z)
  obtain ⟨c, hconst⟩ := hcomp.mdifferentiable (by simp) |>.exists_eq_const_of_compactSpace
  exact (congrFun hconst ⟨x, hx⟩).trans (congrFun hconst ⟨y, hy⟩).symm

omit e in
/-- Density of regular values suffices. Only those fibers need be connected. -/
theorem eq_of_same_fiber_curve
    (ho : IsOpenMap p) (hpr : IsProperMap p)
    (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (p ⁻¹' U))
    {x y : M} (hx : p x ∈ U) (hy : p x = p y) : f x = f y := by
  by_contra hne
  obtain ⟨V, W, hV, hW, hxV, hyW, hdis⟩ := t2_separation hne
  have hP : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
  have hxP : x ∈ p ⁻¹' U := hx
  have hyP : y ∈ p ⁻¹' U := by change p y ∈ U; rw [← hy]; exact hx
  have hfx : ContinuousAt f x := ((hf x hxP).contMDiffAt (hP.mem_nhds hxP)).continuousAt
  have hfy : ContinuousAt f y := ((hf y hyP).contMDiffAt (hP.mem_nhds hyP)).continuousAt
  obtain ⟨Ox, hOx, hOxOpen, hxOx⟩ := mem_nhds_iff.mp
    (inter_mem (hfx.preimage_mem_nhds (hV.mem_nhds hxV)) (hP.mem_nhds hxP))
  obtain ⟨Oy, hOy, hOyOpen, hyOy⟩ := mem_nhds_iff.mp
    (inter_mem (hfy.preimage_mem_nhds (hW.mem_nhds hyW)) (hP.mem_nhds hyP))
  have hbase : p x ∈ p '' Ox ∩ p '' Oy := ⟨⟨x, hxOx, rfl⟩, ⟨y, hyOy, hy.symm⟩⟩
  obtain ⟨b, hb, hreg⟩ := (dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap).inter_open_nonempty _
    ((ho Ox hOxOpen).inter (ho Oy hOyOpen)) ⟨p x, hbase⟩
  obtain ⟨x', hx', hx'b⟩ := hb.1
  obtain ⟨y', hy', hy'b⟩ := hb.2
  have hbU : b ∈ U := by
    rw [← hx'b]
    exact (hOx hx').2
  let L : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x'
  have hL : Surjective L := hreg x' hx'b
  obtain ⟨e'⟩ := nonempty_linearEquiv_ker_prod L hL
  have he := eq_of_compact_regularFiber e' hp hreg (hpr.isCompact_preimage isCompact_singleton)
    (hconn b hreg) hbU hU hf hx'b hy'b
  have hyW' : f x' ∈ W := by rw [he]; exact (hOy hy').1
  exact Set.disjoint_left.mp hdis (hOx hx').1 hyW'

end ComplexGeometry
