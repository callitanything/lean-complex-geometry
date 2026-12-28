module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Locally free sheaves from local isomorphisms with the unit

Use the usual opens, their over-categories and the single-generator free
module. A trivialization over each member of an open cover supplies both
local freeness and finite type.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X : TopCat.{0}} {R : TopCat.Sheaf RingCat.{0} X}
  {M : SheafOfModules.{0} R} {ι : Type} {U : ι → Opens X}

/-- A trivialization on each member of an open covering gives local
generators indexed by the one-element type. -/
def localGeneratorsOfUnitIso (hU : iSup U = ⊤)
    (e : ∀ i, SheafOfModules.unit (R.over (U i)) ≅ M.over (U i)) :
    M.LocalGeneratorsData.{0} where
  I := ι
  X := U
  coversTop := (Opens.coversTop_iff X U).mpr hU
  generators i :=
    let φ : SheafOfModules.free (R := R.over (U i)) Unit ≅ M.over (U i) :=
      coproductUniqueIso (fun _ : Unit ↦ SheafOfModules.unit (R.over (U i))) ≪≫ e i
    (SheafOfModules.free.generatingSections (R := R.over (U i)) Unit).ofEpi φ.hom

theorem isLocallyFree_of_localUnitIso (hU : iSup U = ⊤)
    (e : ∀ i, SheafOfModules.unit (R.over (U i)) ≅ M.over (U i)) :
    M.IsLocallyFree := by
  refine ⟨⟨localGeneratorsOfUnitIso hU e, ?_⟩⟩
  constructor
  intro i
  let φ : SheafOfModules.free (R := R.over (U i)) Unit ≅ M.over (U i) :=
    coproductUniqueIso (fun _ : Unit ↦ SheafOfModules.unit (R.over (U i))) ≪≫ e i
  change IsIso ((SheafOfModules.free.generatingSections (R := R.over (U i)) Unit).ofEpi φ.hom).π
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  erw [Category.id_comp]
  exact Iso.isIso_hom φ

theorem isFiniteType_of_localUnitIso (hU : iSup U = ⊤)
    (e : ∀ i, SheafOfModules.unit (R.over (U i)) ≅ M.over (U i)) :
    M.IsFiniteType := by
  refine ⟨⟨localGeneratorsOfUnitIso hU e, ?_⟩⟩
  constructor
  intro i
  constructor
  exact inferInstanceAs (Finite Unit)

end ComplexGeometry
