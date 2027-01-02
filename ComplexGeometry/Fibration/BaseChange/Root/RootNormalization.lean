module

import ComplexGeometry.Fibration.BaseChange.Root.RootChartGraphs
import ComplexGeometry.LineBundle.Root.Presentation.Multiplicity
import ComplexGeometry.Analysis.Hypersurface.Graph.GraphQuotient
import ComplexGeometry.Analysis.Hypersurface.Graph.GraphNormalization
import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquationReduced
public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches
public import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquation
public import ComplexGeometry.Fibration.BaseChange.Root.RootSheetGerm
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
import ComplexGeometry.Manifold.Chart.ChartFunctions
import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquationPrime

/-!
# The local rings of the power base change and their normalization
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
  {x : M} (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0)

/-- In the product chart the local ring modulo the actual equation embeds
in the product of the sheet rings by restriction. That product is finite
and is the integral closure in the total ring of fractions. -/
def NormalizesAt (x : M) (z : ℂ) : Prop :=
  let a := chartAt E x x
  let g := f ∘ (chartAt E x).symm
  let R := AnalyticGerm ℂ a
  let B := AnalyticGerm ℂ (a, z)
  let I := D.Branch x z
  ∃ (hg : AnalyticAt ℂ g a)
    (G : GraphBranches a z {p : E × ℂ | p.2 ^ D.multiplicity = g p.1} I),
      (∀ i, G.branch i = D.branchAt x i.val) ∧
      (∃ e : (B ⧸ Ideal.span {ofAnalyticAt _ (analyticAt_powerEquation hg D.multiplicity z)}) ≃+* G.ring,
        ∀ b, (e (Ideal.Quotient.mk _ b)).val = G.restrict b) ∧
      Module.Finite G.ring (I → R) ∧ IsFractionRing G.ring (I → FractionRing R) ∧
        IsIntegralClosure (I → R) G.ring (I → FractionRing R)

include hn in
theorem normalizesAt (z : ℂ) : D.NormalizesAt x z := by
  let : Finite (D.Sheet x) := D.finite_sheet x
  have hg : AnalyticAt ℂ (f ∘ (chartAt E x).symm) (chartAt E x x) :=
    (analyticAt_symm_chart_iff x (mem_chart_source E x)).mpr (D.contMDiff x)
  obtain ⟨G, hG⟩ := D.exists_graphBranches hn z
  have hs := squarefree_powerEquation hg (frequently_ne_zero_in_chart (E := E) hn) D.positive z
  have hZ : ∀ᶠ p in 𝓝 (chartAt E x x, z),
      p ∈ {p : E × ℂ | p.2 ^ D.multiplicity = f ((chartAt E x).symm p.1)} ↔
        powerEquation (f ∘ (chartAt E x).symm) D.multiplicity p = 0 := by
    exact Filter.Eventually.of_forall (fun p ↦ by simp [powerEquation, sub_eq_zero])
  refine ⟨hg, G, hG, G.exists_quotientEquiv _ hs hZ, G.finite, G.isFractionRing,
    G.isIntegralClosure⟩

end RootPresentation

end ComplexGeometry
