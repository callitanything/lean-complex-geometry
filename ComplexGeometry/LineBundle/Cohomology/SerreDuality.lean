module

import ComplexGeometry.Sheaf.Duality.Dimensions
public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Duality.Groups.Basic
public import ComplexGeometry.Sheaf.Duality.Groups.Comparison
public import ComplexGeometry.Sheaf.Duality.Groups.Equivalence

/-!
# Serre duality for the cohomology of a holomorphic line bundle

Transport the duality map along the cohomology comparisons. The induced
functional is linear over the complex numbers. The equivalence here uses
the chosen coordinate identification of the model. The numerical
consequences do not mention this choice.
-/

@[expose] public noncomputable section

open Module IsManifold CategoryTheory
open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {ι : Type*} (L : LineCocycle E X ι)

open ANNS.ChapterIII.ComplexGeometry

namespace LineCocycle

open SerreDuality

set_option maxHeartbeats 1400000 in
/-- Serre duality in complementary degrees `q + l = n` on a compact Hausdorff complex manifold of
dimension `n`, from `H^q(L)` to the dual of `H^l(Hom(L, K))`, where `K` is the canonical line. It
depends on the linear coordinates `e`. For fixed classes,
`SerreDuality.serreCohomologyEquiv_line_change` gives the determinant by which a change of
coordinates multiplies the value. By `SerreDuality.topDualityEquiv_line` the coordinate-free
`SerreDuality.topDualityEquiv` is `(-1)^q` times this map, after evaluation of top forms in `e`. -/
def serreCohomologyEquiv {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (h : q + l = n) :
    L.cohomology q ≃ₗ[ℂ] Module.Dual ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  (groupComparison E X e L.moduleSheaf q).symm.trans
    ((groupEquiv (ANNSComparison.pure E X e) (bundleIso E X e L) h).trans
      (groupDualLine E X e L l).symm.dualMap)

/-- On a compact Hausdorff complex manifold of dimension `n`, identify `H^n(L)` with the dual of the
space of homomorphisms from `L` to the canonical line. This is `serreCohomologyEquiv` with `l = 0`,
and it depends on the linear coordinates `e` by the determinant in
`SerreDuality.topCohomologyEquiv_line_change`. It is `(-1)^n` times `SerreDuality.topDualityEquiv`
after sections are carried to top-form coefficients in `e`, by
`SerreDuality.topCohomologyEquiv_eq_topDuality`. -/
def topCohomologyEquiv {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    L.cohomology n ≃ₗ[ℂ] Module.Dual ℂ (L.homLine (canonicalLine E X)).sections :=
  (L.serreCohomologyEquiv e (Nat.add_zero n)).trans
    (L.homLine (canonicalLine E X)).cohomologyZero.symm.dualMap

/-- Equality of dimensions for any two complementary degrees. -/
theorem finrank_serre {q l : ℕ} (h : q + l = finrank ℂ E) :
    finrank ℂ (L.cohomology q) =
      finrank ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  dual_line E X (ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm) L h

/-- Dimension of top cohomology in terms of global sections. -/
theorem finrank_top_cohomology :
    finrank ℂ (L.cohomology (finrank ℂ E)) =
      finrank ℂ (L.homLine (canonicalLine E X)).sections :=
  (L.finrank_serre (Nat.add_zero _)).trans
    (L.homLine (canonicalLine E X)).cohomologyZero.finrank_eq

/-- Vanishing above the dimension for any holomorphic line bundle. -/
theorem subsingleton_cohomology_of_finrank_lt {q : ℕ} (hq : finrank ℂ E < q) :
    Subsingleton (L.cohomology q) :=
  vanishes_line E X (ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm) L hq

end LineCocycle

end ComplexGeometry
