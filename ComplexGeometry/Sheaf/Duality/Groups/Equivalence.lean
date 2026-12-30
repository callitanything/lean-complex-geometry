module

public import ANNS.ChapterIII.SerreSheafDuality
public import ANNS.ChapterIII.SerreMetricExistence

/-!
# Serre duality for groups with arbitrary bundle coefficients
-/

@[expose] public noncomputable section

open ANNS.ChapterIII.ComplexGeometry CategoryTheory
open Module

namespace ComplexGeometry.SerreDuality

/-- Use the sheaf pairing and finite dimensionality to obtain the algebraic dual. -/
def groupEquiv {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {A : Atlas Y} {F : Serre.Coefficients A} {r n q l : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n) (u : F ≅ B.sheaf) (h : q + l = n) :
    Serre.Group A F q ≃ₗ[ℂ] Module.Dual ℂ (Serre.Group A (Serre.twist b F) l) := by
  have := (Serre.finite_pair b u q l).2
  let c : Module.Dual ℂ (Serre.Group A (Serre.twist b F) l) ≃ₗ[ℂ]
      StrongDual ℂ (Serre.Group A (Serre.twist b F) l) := LinearMap.toContinuousLinearMap
  exact (Serre.induced u (Tangent.Hermitian.choose b) h).toLinearEquiv.trans c.symm

set_option backward.isDefEq.respectTransparency false in
/-- Complementary cohomology groups have equal complex dimension. -/
theorem comparison_abstract
    {n : ℕ}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {F : SheafOfModules.{0} A.scalarSheaf} {r : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n)
    (u : F ≅ B.sheaf) {q l : ℕ} (h : q+l = n) :
    finrank ℂ (Serre.Group A F q) = finrank ℂ (Serre.Group A (Serre.twist b F) l) :=
  (groupEquiv b u h).finrank_eq.trans Subspace.dual_finrank_eq

end ComplexGeometry.SerreDuality
