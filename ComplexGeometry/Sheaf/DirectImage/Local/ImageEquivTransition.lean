module

import ComplexGeometry.Sheaf.DirectImage.HigherImageRestriction
public import ComplexGeometry.Sheaf.Module.Gluing.OpenEquivOn
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap

/-!
# Restriction and change of local isomorphisms on the higher image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicModule

namespace OpenImage

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A C : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens Y} (q : ℕ)

local notation "πp" => TopCat.ofHom (ContinuousMap.mk p hp.continuous)
local notation "T" => pre πp U
local notation "σp" => holomorphicStructureMap hp
local notation "res" => Oka.Stein.Open.restrict

theorem equivOn_imageIso_restrict (i : V ≤ U) (e : res T A ≅ res T C)
    (k : res (pre πp V) A ≅ res (pre πp V) C)
    (h : RestrictsTo e.hom (pre_le πp i) k.hom) (s : onOpen (higherDirectImage hp A q) V) :
    equivOn (imageIso σp U q e) i s = equivOn (imageIso σp V q k) le_rfl s :=
  imageMap_restrictsTo σp q i h (le_refl V) s

theorem equivOn_imageIso_smul (e k : res T A ≅ res T C) (a : HolomorphicFunction F U)
    (h : e.hom = k.hom ≫ (localScalar (E := E) (U := T) (pull σp U a)).app (res T C))
    (s : onOpen (higherDirectImage hp A q) U) :
    equivOn (imageIso σp U q e) le_rfl s = a • equivOn (imageIso σp U q k) le_rfl s := by
  change onSections (imageMap σp U q e.hom) le_rfl s =
    (show Coeff (holomorphicStructureSheaf F Y) U from a) •
      onSections (imageMap σp U q k.hom) le_rfl s
  erw [h, imageMap_comp, onSections_comp, imageMap_scalar σp U q (coeff_comm E X)
    (coeff_comm F Y) a, onSections_scalar, ρ_id]

end OpenImage

end ComplexGeometry
