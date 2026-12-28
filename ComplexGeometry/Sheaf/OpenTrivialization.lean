module

public import Oka.OpenRestriction

/-!
# Restricting a local trivialization to a smaller open subspace
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite Oka.Stein

namespace ComplexGeometry

variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {M : SheafOfModules.{0} R} {U V : Opens X}

/-- Transport a trivialization over the site of opens over `U` to the
usual opens of the subspace `V`. -/
def restrictUnitIso (i : V ≤ U) (e : SheafOfModules.unit (R.over U) ≅ M.over U) :
    SheafOfModules.unit (Open.ring V R) ≅ Open.restrict V M := by
  let j := fun W : (Opens V)ᵒᵖ ↦
    op (Over.mk (homOfLE ((Open.up_le V (Y := W.unop)).trans i)))
  let a := (SheafOfModules.forget _).mapIso e
  refine (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦ (PresheafOfModules.evaluation _ (j W)).mapIso a) ?_)
  intro A B f
  let b : j A ⟶ j B := (Over.homMk (homOfLE (Open.up_mono V f.unop.le))).op
  exact a.hom.naturality b

end ComplexGeometry
