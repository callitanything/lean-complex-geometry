module

public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong
public import ComplexGeometry.Sheaf.Open.Restriction.OpenConnecting

/-!
# Naturality of connecting classes under morphisms of short exact sequences
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {T R : ShortComplex (AbSheaf X)}
  (hT : T.ShortExact) (hR : R.ShortExact) (u : T ⟶ R)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

theorem alongConnecting_natural {Y : TopCat.{0}} (i : Y ⟶ X) {D : Opens X}
    (h : ⊤ ≤ BaseMap.pre i D) (s : S T.X₃.obj D) :
    alongConnecting i hR h (u.τ₃.hom.app (op D) s) =
      Sheaf.H.map ((BaseMap.inv i).map u.τ₁) 1 (alongConnecting i hT h s) := by
  change connectingS (hR.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop _).symm (along i R.X₃ h (u.τ₃.hom.app (op D) s))) =
      Sheaf.H.map ((BaseMap.inv i).map u.τ₁) 1
        (connectingS (hT.map_of_exact (BaseMap.inv i)) 0
          ((BaseMap.atTop _).symm (along i T.X₃ h s)))
  rw [along_map]
  have hn := Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Y))
    ((BaseMap.inv i).map u.τ₃) (along i T.X₃ h s)
  change connectingS (hR.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop ((BaseMap.inv i).obj R.X₃)).symm
      (((BaseMap.inv i).map u.τ₃).hom.app (op ⊤) (along i T.X₃ h s))) =
      Sheaf.H.map ((BaseMap.inv i).map u.τ₁) 1
        (connectingS (hT.map_of_exact (BaseMap.inv i)) 0
          ((BaseMap.atTop ((BaseMap.inv i).obj T.X₃)).symm (along i T.X₃ h s)))
  rw [← hn]
  exact (Sheaf.H.δ_naturality 0 1 rfl (hT.map_of_exact (BaseMap.inv i))
    (hR.map_of_exact (BaseMap.inv i)) ((BaseMap.inv i).mapShortComplex.map u)
    ((BaseMap.atTop _).symm (along i T.X₃ h s)))

theorem openConnecting_natural (D : Opens X) (s : S T.X₃.obj D) :
    openConnecting hR D (u.τ₃.hom.app (op D) s) =
      Sheaf.H.map ((BaseMap.inv (Trace.incl (D : Set X))).map u.τ₁) 1
        (openConnecting hT D s) := by
  exact alongConnecting_natural hT hR u (Trace.incl (D : Set X))
    (Trace.top_le_tr (Set.Subset.refl (D : Set X))) s

end DirectImage

end ComplexGeometry
