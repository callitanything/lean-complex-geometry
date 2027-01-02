module

public import ComplexGeometry.Sheaf.Function.HolomorphicRestriction
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection
public import ComplexGeometry.Sheaf.Function.ComplexValues

/-!
# Injection of real cohomology for compact analytic hypersurfaces
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {Z : Set M} {G : Type} [AddCommGroup G]

variable (E Z) in
def constantToRestrictions (k : G →+ ℂ) :
    GX (TopCat.of Z) G ⟶ (holomorphicRestrictions E Z).sheaf :=
  (locallyConstant (TopCat.of Z) G).map (holomorphicRestrictions E Z) k (by
    intro U f hf x
    refine ⟨fun _ ↦ k (f x), contMDiffAt_const, ?_⟩
    filter_upwards [hf.eventually_eq x] with y hy
    exact congrArg k hy
  )

variable [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
  (h : IsAnalyticHypersurface E Z)

include h in
def IsAnalyticHypersurface.complexValues :
    ComplexValues (holomorphicRestrictions E Z).sheaf where
  eval U := {
    toFun := fun s ↦ s.val
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl
  }
  restrict := by
    intro V W e s x
    rfl
  continuous := by
    intro V s
    exact IsHolomorphicRestriction.continuous s.property
  minimum := by
    intro V s
    exact h.constantAtImaginaryMin s.property

include h in
theorem IsAnalyticHypersurface.injective_H_one [CompactSpace ↥Z] [PreconnectedSpace ↥Z]
    (k : G →+ ℂ) (hi : Injective k) (hr : ∀ g, (k g).im = 0) :
    Injective (Sheaf.H.map (constantToRestrictions E Z k) 1) := by
  apply ComplexValues.Extends.injective_H_one (L := h.complexValues) (k := k) ?_ hi hr
  intro V s x
  rfl

end ComplexGeometry
