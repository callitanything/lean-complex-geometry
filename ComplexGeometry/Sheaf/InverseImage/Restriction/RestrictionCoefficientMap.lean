module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantInclusion

/-!
# Pulling back a coefficient morphism to an arbitrary subspace
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X : TopCat.{0}} (Z : Set X) {P : Type} [AddCommGroup P]
  {H : AbSheaf X} (a : GX X P ⟶ H)

attribute [local instance] isIso_adjoint_constant_inclusion

set_option backward.isDefEq.respectTransparency false

/-- Transport a coefficient morphism by the canonical isomorphism
between the inverse image of a constant sheaf and the constant sheaf. -/
def coefficientOnSubset :
    GX (TopCat.of Z) P ⟶ (BaseMap.inv (Trace.incl Z)).obj H :=
  inv (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)) ≫
    (BaseMap.inv (Trace.incl Z)).map a

theorem coefficientOnSubset_square :
    a ≫ BaseMap.unit (Trace.incl Z) H =
      BaseMap.constant (Trace.incl Z) P ≫
        (BaseMap.push (Trace.incl Z)).map (coefficientOnSubset Z a) := by
  let i := Trace.incl Z
  have hn := (BaseMap.adj i).unit.naturality a
  simp only [Functor.id_map, Functor.comp_map] at hn
  have hu : BaseMap.constant i P = BaseMap.unit i (GX X P) ≫
      (BaseMap.push i).map (BaseMap.adjoint i (BaseMap.constant i P)) :=
    ((BaseMap.adj i).homEquiv _ _).apply_symm_apply (BaseMap.constant i P) |>.symm
  dsimp only [i] at hn hu
  rw [hn, hu, Category.assoc, ← Functor.map_comp]
  simp only [coefficientOnSubset, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

theorem coefficientOnSubset_comp {G : AbSheaf (TopCat.of Z)}
    (d : H ⟶ (BaseMap.push (Trace.incl Z)).obj G) (k : GX (TopCat.of Z) P ⟶ G)
    (h : a ≫ d = BaseMap.constant (Trace.incl Z) P ≫ (BaseMap.push (Trace.incl Z)).map k) :
    coefficientOnSubset Z a ≫ BaseMap.adjoint (Trace.incl Z) d = k := by
  have hs := BaseMap.adjoint_square (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)
    d a k h
  apply (cancel_epi (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P))).1
  simpa [coefficientOnSubset, Category.assoc] using hs.symm

end DirectImage

end ComplexGeometry
