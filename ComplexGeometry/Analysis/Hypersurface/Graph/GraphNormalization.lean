module

public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches
public import ComplexGeometry.Algebra.LocalRing.BranchFractionRing
public import ComplexGeometry.Algebra.LocalRing.BranchIntegralClosure
public import SeveralComplexVariables.AnalyticGerm.Factorization
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Normalization of the ring of restrictions to distinct analytic graphs
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

namespace GraphBranches

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {Z : Set (E × ℂ)} [Finite ι] (G : GraphBranches x z Z ι)

omit [Finite ι] in
theorem separating_tuple :
    ∃ v ∈ G.ring, Injective v := by
  let v := G.restrict (ofAnalyticAt Prod.snd (analyticAt_snd : AnalyticAt ℂ Prod.snd (x, z)))
  refine ⟨v, ?_, ?_⟩
  · exact G.mem_ring.mpr ⟨_, rfl⟩
  · intro i j hij
    apply G.distinct i j
    apply ofAnalyticAt_eq_iff.mp
    simpa only [v, G.restrict_apply] using hij

theorem finite : Module.Finite G.ring (ι → AnalyticGerm ℂ x) := by
  exact Module.Finite.of_restrictScalars_finite (AnalyticGerm ℂ x) G.ring
    (ι → AnalyticGerm ℂ x)

theorem isFractionRing :
    IsFractionRing G.ring (ι → FractionRing (AnalyticGerm ℂ x)) := by
  obtain ⟨v, hv, hi⟩ := G.separating_tuple
  exact FiniteBranches.isFractionRing (FractionRing (AnalyticGerm ℂ x)) hv hi

theorem isIntegralClosure [FiniteDimensional ℂ E] :
    IsIntegralClosure (ι → AnalyticGerm ℂ x) G.ring (ι → FractionRing (AnalyticGerm ℂ x)) := by
  let : IsIntegrallyClosed (AnalyticGerm ℂ x) := inferInstance
  exact FiniteBranches.isIntegralClosure (FractionRing (AnalyticGerm ℂ x)) G.ring

end GraphBranches

end ComplexGeometry
