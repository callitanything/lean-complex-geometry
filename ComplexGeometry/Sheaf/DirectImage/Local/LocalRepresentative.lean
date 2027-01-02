module

import ComplexGeometry.Sheaf.Module.Scalar.LocalMapExt
public import ComplexGeometry.Sheaf.Open.Structure.OpenInclusionUnit
public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections

/-!
# Writing a local map using two global morphisms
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

variable {U V W : Opens X} (g : restrict U L ⟶ restrict U M)

/-- Two local morphisms agree on every ambient open inside the smaller domain. -/
def RestrictsTo (i : V ≤ U) (k : restrict V L ⟶ restrict V M) : Prop :=
  ∀ ⦃D : Opens X⦄ (j : D ≤ V) (s : Sec L D),
    onSections g (j.trans i) s = onSections k j s

/-- The composite of the unit with the direct image of the local morphism. -/
def globalRepresentative : L ⟶ push (inclusionMap U A) (restrict U M) :=
  inclusionUnit U L ≫ (direct (inclusionMap U A)).map g

theorem globalRepresentative_apply (i : V ≤ U) (s : Sec L V) :
    action (globalRepresentative g) V s =
      action (inclusionUnit U M) V (onSections g i s) := by
  change action g (down U V) (rst L (Stein.Open.cut U V) s) =
    rst M (Stein.Open.cut U V) (onSections g i s)
  unfold onSections
  erw [rst_rst M,rst_id M]

theorem globalRepresentative_eq :
    g ≫ (resF U A).map (inclusionUnit U M) = (resF U A).map (globalRepresentative g) := by
  apply ext_onSections
  intro V i s
  rw [onSections_comp, onSections_global, onSections_global, globalRepresentative_apply g i]

variable {g} {i : V ≤ U} {k : restrict V L ⟶ restrict V M}

theorem RestrictsTo.globalRepresentative_eq (h : RestrictsTo g i k) :
    k ≫ (resF V A).map (inclusionUnit U M) = (resF V A).map (globalRepresentative g) := by
  apply ext_onSections
  intro D j s
  rw [onSections_comp, onSections_global, onSections_global, globalRepresentative_apply g (j.trans i),
    h j]

end OpenImage

end ComplexGeometry
