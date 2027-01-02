module

import ComplexGeometry.Surface.Normalization.GermNormalization
import ComplexGeometry.Surface.Normalization.Length
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
public import ComplexGeometry.Curve.Normalization.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.AnalyticSet.Equation.ReducedEquationComap
import ComplexGeometry.Manifold.Germ.GermPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Intersection lengths for germs in a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}

open holomorphicGerms

/-- One normalization, independent of the second germ, computes all proper
local intersection lengths with a reduced equation. -/
theorem IsReducedEquationAt.exists_normalization_length
    (hr : IsReducedEquationAt E S f x) (d : finrank ℂ E = 2) :
    ∃ (U : Opens X) (hx : x ∈ U) (_ : T2Space U)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (i : B → U)
      (h : IsCurveNormalization E ((Subtype.val : U → X) ⁻¹' S) i),
      ∀ {g : X → ℂ} (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x),
        (∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y = x) →
        FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) ∧
        finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) =
          ∑ a ∈ (h.finite ⟨x,hx⟩).toFinset, (curveOrderAt (g ∘ Subtype.val ∘ i) a).toNat := by
  obtain ⟨U,hx,hU,B,hb,hc,hm,ht,i,h,ha,_⟩ :=
    exists_germ_normalization d hr.regular hr.nonzero hr.support
  refine ⟨U,hx,hU,B,hb,hc,hm,ht,i,h,?_⟩
  intro g hg ho
  let b : U := ⟨x,hx⟩
  have hp := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U b
  have hf' := hr.comap hp
  have hg' := hg.comp b hp.contMDiffAt
  obtain ⟨hd,he⟩ := h.length_eq_sum_curveOrder d ha hf' hg' (by
    filter_upwards [hp.contMDiffAt.continuousAt.eventually ho] with y hy hy' hz
    exact Subtype.ext (hy hy' hz))
  let e := quotientPairEquiv (pullbackEquiv hp) (ofFun hr.regular) (ofFun hg)
  have : FiniteDimensional ℂ (↥(holomorphicGerms E b) ⧸
      Ideal.span {pullbackEquiv hp (ofFun hr.regular),pullbackEquiv hp (ofFun hg)}) := hd
  exact ⟨e.symm.toLinearEquiv.finiteDimensional,e.toLinearEquiv.finrank_eq.trans he⟩

end ComplexGeometry
