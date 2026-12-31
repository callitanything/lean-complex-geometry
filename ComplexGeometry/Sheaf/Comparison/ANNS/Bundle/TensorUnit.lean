module

public import ANNS.ChapterII.RankDescentTensorSection

/-!
# The unit of the tensor product on sections

Tensoring a section with the constant function one is inverse to the
unit isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace MonoidalCategory
open ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.Modules
open ANNS.ChapterII.Ringed.RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace ComplexGeometry.ANNSComparison

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u}} {U : Opens X} (M : Modules.Mod X)

/-- The constant function one as a section of the unit module. -/
def oneSection (U : Opens X) : sec (SheafOfModules.unit (ring X)) U :=
  (1 : (ring X).obj.obj (op U))

theorem tensorUnit_pure (s : sec M U) :
    ((tensorUnit X).app M).hom.val.app (op U) (pureTensor s (oneSection U)) = s := by
  let G := PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)
  let ρ := (ρ_ ((underlying X).obj M)).hom
  let P := (underlying X).obj M ⊗ (underlying X).obj (SheafOfModules.unit (ring X))
  let z : P.obj (op U) := s ⊗ₜ (1 : X.presheaf.obj (op U))
  have hz : ρ.app (op U) z = s := by
    change (1 : X.presheaf.obj (op U)) • s = s
    exact one_smul _ _
  have hn := congrArg (fun f ↦ f.app (op U) z) (G.unit.naturality ρ)
  have ht := congrArg (fun f ↦ f.app (op U) s) (G.right_triangle_components M)
  change (G.counit.app M).val.app (op U)
    (((sheafify X).map ρ).val.app (op U) ((G.unit.app P).app (op U) z)) = s
  refine (congrArg ((G.counit.app M).val.app (op U)) hn.symm).trans ?_
  refine Eq.trans ?_ ht
  exact congrArg (fun a ↦ (G.counit.app M).val.app (op U)
    ((G.unit.app ((underlying X).obj M)).app (op U) a)) hz

end ComplexGeometry.ANNSComparison
