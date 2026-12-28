module

public import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedLinear
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalRepresentative
public import ComplexGeometry.Sheaf.Open.Structure.OpenUnitIso

/-!
# Checking agreement of local morphisms after a global postcomposition
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {L M N : SheafOfModules.{0} A}

variable {U V : Opens X} {i : V ≤ U}
  {g : restrict U L ⟶ restrict U M} {k : restrict V L ⟶ restrict V M}

theorem restrictsTo_of_comp (i : V ≤ U) (a : M ⟶ N) (b : L ⟶ N)
    (ha : IsIso ((resF V A).map a))
    (hg : g ≫ (resF U A).map a = (resF U A).map b)
    (hk : k ≫ (resF V A).map a = (resF V A).map b) :
    RestrictsTo g i k := by
  intro D j s
  let e := asIso ((resF V A).map a)
  apply (sectionsEquiv e j).injective
  change onSections ((resF V A).map a) j (onSections g (j.trans i) s) =
    onSections ((resF V A).map a) j (onSections k j s)
  rw [← onSections_comp k, hk, onSections_global, onSections_global]
  have h := congrArg (fun f ↦ onSections f (j.trans i) s) hg
  simpa only [onSections_comp, onSections_global] using h

/-- It suffices to compare two global maps, one of which becomes
invertible after restriction to the smaller open. -/
theorem restrictsTo_iff_exists_comp (i : V ≤ U) :
    RestrictsTo g i k ↔
      ∃ (P : SheafOfModules.{0} A) (a : M ⟶ P) (b : L ⟶ P), IsIso ((resF V A).map a) ∧
        g ≫ (resF U A).map a = (resF U A).map b ∧
          k ≫ (resF V A).map a = (resF V A).map b := by
  constructor
  · intro h
    exact ⟨_,inclusionUnit U M,globalRepresentative g,isIso_inclusionUnit i M,
      globalRepresentative_eq g,h.globalRepresentative_eq⟩
  · rintro ⟨_,a,b,ha,hg,hk⟩
    exact restrictsTo_of_comp i a b ha hg hk

end OpenImage

end ComplexGeometry
