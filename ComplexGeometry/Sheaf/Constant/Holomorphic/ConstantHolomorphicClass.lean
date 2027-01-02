module

import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# Complex scalars on the map from locally constant to holomorphic cohomology
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X]
  {P : Type} [AddCommGroup P]

/-- Change of coefficients in sheaf cohomology with complex scalars on the target. -/
abbrev constantHolomorphicClass (a : P →+ ℂ) (n : ℕ) :
    Hs (GX (TopCat.of X) P) n →+ holomorphicCohomology E X n :=
  Sheaf.H.map (constantToHolomorphic E X a) n

abbrev integralHolomorphicClass (n : ℕ) :
    Hs (GX (TopCat.of X) ℤ) n →+ holomorphicCohomology E X n :=
  constantHolomorphicClass E X (Int.castRingHom ℂ).toAddMonoidHom n

theorem constantHolomorphicClass_smul (c : ℂ) (a : P →+ ℂ) (n : ℕ)
    (x : Hs (GX (TopCat.of X) P) n) :
    constantHolomorphicClass E X (c • a) n x = c • constantHolomorphicClass E X a n x := by
  change Sheaf.H.map (constantToHolomorphic E X (c • a)) n x =
    Sheaf.H.map (additiveSheafMap
      (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E X)) c)) n
      (Sheaf.H.map (constantToHolomorphic E X a) n x)
  rw [constantToHolomorphic_smul, Sheaf.H.map_comp_apply]

theorem constantHolomorphicClass_sub (a d : P →+ ℂ) (n : ℕ)
    (x : Hs (GX (TopCat.of X) P) n) :
    constantHolomorphicClass E X (a - d) n x =
      constantHolomorphicClass E X a n x - constantHolomorphicClass E X d n x := by
  have he : constantToHolomorphic E X (a - d) + constantToHolomorphic E X d =
      constantToHolomorphic E X a := by
    ext U s
    cases U using Opposite.rec with
    | op U =>
      change (_ : HolomorphicFunction E U) = _
      ext y
      change (a - d) (s.val y) + d (s.val y) = a (s.val y)
      simp
  have hh := congrArg (fun q ↦ Sheaf.H.map q n x) he
  rw [Sheaf.H.map_add_apply] at hh
  exact eq_sub_of_add_eq hh

end ComplexGeometry
