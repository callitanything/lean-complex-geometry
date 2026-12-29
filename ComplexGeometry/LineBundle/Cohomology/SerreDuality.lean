module

public import ComplexGeometry.Sheaf.Duality.Dimensions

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

namespace SerreDuality

open ANNS.ChapterIII.ComplexGeometry

/-- Use the sheaf pairing and finite dimensionality to obtain the algebraic dual. -/
def groupEquiv {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {A : Atlas Y} {F : Serre.Coefficients A} {r n q l : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n) (u : F ≅ B.sheaf) (h : q + l = n) :
    Serre.Group A F q ≃ₗ[ℂ] Module.Dual ℂ (Serre.Group A (Serre.twist b F) l) := by
  have := (Serre.finite_pair b u q l).2
  let c : Module.Dual ℂ (Serre.Group A (Serre.twist b F) l) ≃ₗ[ℂ]
      StrongDual ℂ (Serre.Group A (Serre.twist b F) l) := LinearMap.toContinuousLinearMap
  exact (Serre.induced u (Tangent.Hermitian.choose b) h).toLinearEquiv.trans c.symm

end SerreDuality

namespace LineCocycle

open SerreDuality

set_option maxHeartbeats 1400000 in
/-- Serre duality for complementary cohomological degrees on a compact complex manifold. -/
def serreCohomologyEquiv {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (h : q + l = n) :
    L.cohomology q ≃ₗ[ℂ] Module.Dual ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  (groupComparison E X e L.moduleSheaf q).symm.trans
    ((groupEquiv (ANNSComparison.pure E X e) (bundleIso E X e L) h).trans
      (groupDualLine E X e L l).symm.dualMap)

/-- Identify top cohomology with the dual of the space of canonical-valued homomorphisms. -/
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
