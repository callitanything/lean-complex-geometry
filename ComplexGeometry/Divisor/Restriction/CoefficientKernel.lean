module

public import ComplexGeometry.Divisor.Restriction.Cohomology
public import ComplexGeometry.Divisor.Restriction.DivisorRealClasses
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# The kernel of restriction to the full divisor on real periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {F : LineCocycle E X ι} (s : F.sections)

/-- The quotient map before passing to the space underlying the divisor. -/
def divisorCohomologyMap (q : ℕ) :
    holomorphicCohomology E X q →ₗ[ℂ] moduleCohomology (divisorStructureModule s) q :=
  (moduleCohomologyMap q (divisorProjection s (trivial E X))).comp
    (moduleCohomologyMap q (trivialModuleIso E X).inv)

set_option backward.isDefEq.respectTransparency false in
theorem divisorRestriction_eq_zero_of_quotient (Z : Set X)
    {q : ℕ} {x : holomorphicCohomology E X q} (h : divisorCohomologyMap s q x = 0) :
    divisorRestriction s Z q x = 0 := by
  let i := Trace.incl (X := TopCat.of X) Z
  have hz : Sheaf.H.map (divisorQuotient s) q x = 0 := by
    erw [divisorQuotient, Sheaf.H.map_comp_apply]
    exact h
  have he := BaseMap.pullSheaf_square i (divisorRestrictionMap s Z) (BaseMap.unit i _)
    (divisorQuotient s) (𝟙 _) (by erw [(BaseMap.push i).map_id, Category.comp_id]) x
  erw [hz,map_zero,Sheaf.H.map_id_apply] at he
  exact he.symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]

theorem pullConstant_real_eq_zero_of_quotient (hs : s ≠ 0)
    {Z : Set X} [CompactSpace ↥Z] [PreconnectedSpace ↥Z] (hZ : Z = {x | s.val x = 0})
    {x : Hs (GX (TopCat.of X) ℝ) 1}
    (h : divisorCohomologyMap s 1
      (constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom 1 x) = 0) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) ℝ 1 x = 0 := by
  apply injective_H_one_real_divisor s Z hs hZ
  rw [map_zero,← divisorRestriction_constant]
  exact divisorRestriction_eq_zero_of_quotient s Z h

end ComplexGeometry.LineCocycle
