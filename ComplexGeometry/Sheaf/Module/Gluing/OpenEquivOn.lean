module

public import ComplexGeometry.Sheaf.DirectImage.Local.LocalRepresentative
public import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedLinear
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Local equivalences of holomorphic modules on smaller opens
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

open HolomorphicModule

variable (e : Oka.Stein.Open.restrict U L ≅ Oka.Stein.Open.restrict U M)

/-- The induced equivalence on ambient sections. -/
def equivOn (i : V ≤ U) :
    onOpen L V ≃ₗ[HolomorphicFunction E V] onOpen M V :=
  sectionsEquiv e i

theorem equivOn_res (i : V ≤ U) (j : W ≤ V) (s : onOpen L V) :
    HolomorphicModule.restrict M j (equivOn e i s) =
      equivOn e (j.trans i) (HolomorphicModule.restrict L j s) :=
  onSections_restrict e.hom j i s

theorem equivOn_comp (k : Oka.Stein.Open.restrict U M ≅ Oka.Stein.Open.restrict U N)
    (i : V ≤ U) (s : onOpen L V) :
    equivOn (e ≪≫ k) i s = equivOn k i (equivOn e i s) :=
  onSections_comp e.hom k.hom i s

theorem equivOn_global (a : L ≅ M) (i : V ≤ U) (s : onOpen L V) :
    equivOn ((resF U _).mapIso a) i s = a.hom.val.app (op V) s :=
  onSections_global a.hom i s

theorem equivOn_restrictsTo (k : Oka.Stein.Open.restrict V L ≅ Oka.Stein.Open.restrict V M)
    (i : V ≤ U) (h : RestrictsTo e.hom i k.hom) (j : W ≤ V) (s : onOpen L W) :
    equivOn e (j.trans i) s = equivOn k j s :=
  h j s

end OpenImage

end ComplexGeometry
