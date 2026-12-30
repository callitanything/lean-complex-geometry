module

public import ANNS.ChapterIII.SerreSheafCoefficients
public import ANNS.ChapterIII.ExcessDolbeault

/-!
# Cohomology vanishing above the dimension for bundle coefficients
-/

@[expose] public noncomputable section

open ANNS.ChapterIII.ComplexGeometry CategoryTheory
open Module

namespace ComplexGeometry.SerreDuality

/-- Bundle-valued cohomology vanishes in degrees above the complex dimension. -/
theorem exceeds_abstract
    {n : ℕ}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {F : SheafOfModules.{0} A.scalarSheaf} {r : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n)
    (u : F ≅ B.sheaf) {q : ℕ} (h : n < q) :
    Subsingleton (Serre.Group A F q) := by
  have := HolBundle.Presentation.Hodge.dol_excess (P:=B.data) (p:=0) (q:=q) b (Or.inr h)
  exact (Serre.ordinary b u q).symm.injective.subsingleton

end ComplexGeometry.SerreDuality
