module

public import ComplexGeometry.Sheaf.Module.Gluing.GlueOpenValues
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison

/-!
# Gluing compatible isomorphisms of holomorphic modules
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

variable {ι : Type*} (D : ι → Opens X) (hd : ∀ x : X, ∃ i, x ∈ D i)
  (e : ∀ i, Oka.Stein.Open.restrict (D i) L ≅ Oka.Stein.Open.restrict (D i) M)
  (he : ∀ (i j : ι) ⦃T : Opens X⦄ (hi : T ≤ D i) (hj : T ≤ D j) (s : onOpen L T),
    equivOn (e i) hi s = equivOn (e j) hj s)

def gluedMap (U : Opens X) : onOpen L U →ₗ[HolomorphicFunction E U] onOpen M U where
  toFun := gluedValue D hd e he
  map_add' s t := by
    apply eq_of_locally_eq M _ (fun _ ↦ inf_le_left) (cover_inf D hd U)
    intro i
    simp only [restrict_gluedValue D hd e he i _ inf_le_right,map_add]
  map_smul' a s := by
    apply eq_of_locally_eq M _ (fun _ ↦ inf_le_left) (cover_inf D hd U)
    intro i
    simp only [restrict_gluedValue D hd e he i _ inf_le_right,map_smulₛₗ,RingHom.id_apply]

theorem gluedMap_res (j : V ≤ U) (s : onOpen L U) :
    HolomorphicModule.restrict M j (gluedMap D hd e he U s) =
      gluedMap D hd e he V (HolomorphicModule.restrict L j s) := by
  apply eq_of_locally_eq M _ (fun _ ↦ inf_le_left) (cover_inf D hd V)
  intro i
  simp only [gluedMap,LinearMap.coe_mk,AddHom.coe_mk,restrict_restrict,
    restrict_gluedValue D hd e he i _ inf_le_right]

theorem gluedMap_apply (i : ι) (h : U ≤ D i) (s : onOpen L U) :
    gluedMap D hd e he U s = equivOn (e i) h s := by
  change gluedValue D hd e he s = _
  simpa only [restrict_self] using restrict_gluedValue D hd e he i le_rfl h s

include hd he in
theorem gluedMap_bijective_near (U : Opens X) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Bijective (gluedMap D hd e he V) := by
  obtain ⟨i,hi⟩ := hd x
  refine ⟨U ⊓ D i,⟨hx,hi⟩,inf_le_left,?_⟩
  rw [show ⇑(gluedMap D hd e he (U ⊓ D i)) = ⇑(equivOn (e i) inf_le_right) from
    funext (gluedMap_apply D hd e he i inf_le_right)]
  exact LinearEquiv.bijective _

/-- Glue compatible module isomorphisms on open subspaces. -/
def glueIso : L ≅ M :=
  isoOfBasis (gluedMap D hd e he) (fun _ _ ↦ gluedMap_res D hd e he)
    (gluedMap_bijective_near D hd e he)

theorem glueIso_hom_apply (i : ι) (h : U ≤ D i) (s : onOpen L U) :
    (show onOpen M U from (glueIso D hd e he).hom.val.app (op U) s) = equivOn (e i) h s :=
  (isoOfBasis_hom_apply (gluedMap D hd e he) (fun _ _ ↦ gluedMap_res D hd e he)
    (gluedMap_bijective_near D hd e he) U s).trans (gluedMap_apply D hd e he i h s)

end OpenImage

end ComplexGeometry
