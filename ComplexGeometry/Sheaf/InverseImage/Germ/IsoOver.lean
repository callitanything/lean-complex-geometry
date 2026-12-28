module

public import ComplexGeometry.Sheaf.Module.Gluing.OpenEquivOn

/-!
# Recovering a subspace isomorphism from ambient equivalences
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

variable (a : ∀ ⦃D : Opens X⦄, D ≤ U →
    onOpen L D ≃ₗ[HolomorphicFunction E D] onOpen M D)
  (ha : ∀ ⦃D T : Opens X⦄ (i : D ≤ U) (j : T ≤ D) (s : onOpen L D),
    HolomorphicModule.restrict M j (a i s) = a (j.trans i) (HolomorphicModule.restrict L j s))

/-- Regard compatible isomorphisms on the ambient subopens of an open
as an isomorphism on the subspace. -/
def isoOver :
    Oka.Stein.Open.restrict U L ≅ Oka.Stein.Open.restrict U M :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun P ↦ (a (up_le U (Y := unop P))).toModuleIso) (by
      intro P Q i
      ext s
      exact (ha (up_le U) (up_mono U i.unop.le) s).symm))

theorem isoOver_hom_apply (P : Opens U) (s : onOpen L (up U P)) :
    action (isoOver a ha).hom P s = a (up_le U) s := by
  change (((SheafOfModules.forget _).map (isoOver a ha).hom).app (op P)) s = _
  simp only [isoOver, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

theorem equivOn_isoOver (i : V ≤ U) (s : onOpen L V) :
    equivOn (isoOver a ha) i s = a i s := by
  change rst M (down_le U i) (action (isoOver a ha).hom (down U V)
    (HolomorphicModule.restrict L (Stein.Open.cut U V) s)) = _
  erw [isoOver_hom_apply]
  exact (ha (up_le U) (down_le U i) (HolomorphicModule.restrict L (Stein.Open.cut U V) s)).trans
    (by rw [restrict_restrict,restrict_self])

end OpenImage

end ComplexGeometry
