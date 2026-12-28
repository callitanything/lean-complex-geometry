module

public import SeveralComplexVariables.AnalyticGerm
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Algebra.Pi

/-!
# Restriction of analytic germs to the local branches of a union of graphs
-/

@[expose] public noncomputable section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {Z : Set (E × ℂ)}

/-- A family of distinct graph germs through the same point.
The support condition is local in the product. -/
structure GraphBranches (x : E) (z : ℂ) (Z : Set (E × ℂ)) (ι : Type*) where
  branch : ι → E → ℂ
  analytic : ∀ i, AnalyticAt ℂ (branch i) x
  value : ∀ i, branch i x = z
  distinct : ∀ i j, branch i =ᶠ[𝓝 x] branch j → i = j
  support : ∀ᶠ p in 𝓝 (x, z), p ∈ Z ↔ ∃ i, p.2 = branch i p.1

namespace GraphBranches

variable (G : GraphBranches x z Z ι)

/-- Restrict an ambient germ to every branch. -/
def restrict : AnalyticGerm ℂ (x, z) →ₐ[ℂ] (ι → AnalyticGerm ℂ x) :=
  AlgHom.pi fun i ↦ pullbackOfEq (fun y ↦ (y, G.branch i y))
    (analyticAt_id.prod (G.analytic i)) (Prod.ext rfl (G.value i))

theorem restrict_apply (u : E × ℂ → ℂ) (hu : AnalyticAt ℂ u (x, z)) (i : ι) :
    G.restrict (ofAnalyticAt u hu) i =
      ofAnalyticAt (fun y ↦ u (y, G.branch i y))
        (hu.comp_of_eq (analyticAt_id.prod (G.analytic i)) (Prod.ext rfl (G.value i))) := by
  exact pullbackOfEq_ofAnalyticAt (y := (x, z)) (fun y ↦ (y, G.branch i y))
    (analyticAt_id.prod (G.analytic i)) (Prod.ext rfl (G.value i)) u hu

theorem diagonal_mem (a : AnalyticGerm ℂ x) :
    algebraMap (AnalyticGerm ℂ x) (ι → AnalyticGerm ℂ x) a ∈ G.restrict.range := by
  obtain ⟨u, hu, rfl⟩ := exists_rep a
  have hu' : AnalyticAt ℂ (u ∘ Prod.fst) (x, z) := hu.comp analyticAt_fst
  refine ⟨ofAnalyticAt (u ∘ Prod.fst) hu', ?_⟩
  funext i
  change G.restrict (ofAnalyticAt (u ∘ Prod.fst) hu') i = ofAnalyticAt u hu
  rw [G.restrict_apply]
  rfl

/-- The image of all ambient germs under restriction, with its diagonal action. -/
def ring : Subalgebra (AnalyticGerm ℂ x) (ι → AnalyticGerm ℂ x) where
  toSubsemiring := G.restrict.range.toSubsemiring
  algebraMap_mem' := G.diagonal_mem

theorem mem_ring {a : ι → AnalyticGerm ℂ x} :
    a ∈ G.ring ↔ ∃ b : AnalyticGerm ℂ (x, z), G.restrict b = a := by
  rfl

end GraphBranches

end ComplexGeometry
