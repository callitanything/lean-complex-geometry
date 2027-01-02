module

public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
import ComplexGeometry.Topology.Cohomology.Support.TopEvaluation
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass

/-!
# Top classes represented at a single point
-/

public section

open CategoryTheory TauCeti Set Module

namespace ComplexGeometry.Singular.Supported

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] {n : ℕ} (o : HomologicalOrientation X E n)
  (hd : finrank ℝ E = n) (M : ModuleCat.{0} ℤ) {x : X}

theorem eval_forget (a : Supported {x} M n) :
    o.evalFundamentalClass hd M (ContinuousMap.id X) (forget a) = localEval (o x) a := by
  have h : (TopPair.ofSubset (X := TopCat.of X) {x}ᶜ).singularHomologyπ
      integerCoefficients.{0} n (o.fundamentalClass hd) = (o x).val :=
    (o.singularHomologyπ_fundamentalClass hd (isCompact_singleton (x := x))).trans
      (o.fundamentalClassOn_singleton hd x _)
  rw [HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_id]
  refine (TopPair.singularKronecker_singularCohomologyπ_apply
    (TopPair.ofSubset (X := TopCat.of X) {x}ᶜ) ℤ n a (o.fundamentalClass hd)).trans ?_
  rw [h]
  rfl

include o hd in
theorem bijective_forget_point [ConnectedSpace X] :
    Function.Bijective (forget (S := {x}) (n := n) (M := M)) := by
  have hf := bijective_evalFundamentalClass o hd M
  have hg := bijective_localEval (M := M) (chartAt E x) (mem_chart_source E x) hd (o x)
  have e : o.evalFundamentalClass hd M (ContinuousMap.id X) ∘ forget (S := {x}) =
      localEval (o x) := funext (eval_forget o hd M)
  rw [← e] at hg
  exact ⟨hg.1.of_comp, fun a ↦ by
    obtain ⟨u, hu⟩ := hg.2 (o.evalFundamentalClass hd M (ContinuousMap.id X) a)
    exact ⟨u, hf.1 hu⟩⟩

end ComplexGeometry.Singular.Supported
