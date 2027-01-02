module

public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections

/-!
# The action of a morphism on the ambient stalks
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

variable (g : restrict U L ⟶ restrict U M) (hx : x ∈ U)

include hx in
theorem exists_stalkValue (v : moduleStalk L x) :
    ∃ w : moduleStalk M x, ∀ {D : Opens X} (i : D ≤ U) (h : x ∈ D)
      (s : Sec L D), moduleGerm L h s = v → moduleGerm M h (onSections g i s) = w := by
  obtain ⟨V,j,hv,t,rfl⟩ := exists_moduleGerm v hx
  refine ⟨moduleGerm M hv (onSections g j t),?_⟩
  intro D i h s hs
  obtain ⟨W,hw,k,l,he⟩ := moduleGerm_eq hs
  rw [← moduleGerm_res k hw, ← moduleGerm_res l hw (onSections g j t),
    onSections_restrict, onSections_restrict, he]

def onStalk (hx : x ∈ U) (v : moduleStalk L x) : moduleStalk M x :=
  (exists_stalkValue g hx v).choose

theorem onStalk_germ (i : V ≤ U) (hv : x ∈ V) (s : Sec L V) :
    onStalk g (i hv) (moduleGerm L hv s) = moduleGerm M hv (onSections g i s) :=
  ((exists_stalkValue g (i hv) _).choose_spec i hv s rfl).symm

theorem onStalk_comp (k : restrict U M ⟶ restrict U N) (v : moduleStalk L x) :
    onStalk (g ≫ k) hx v = onStalk k hx (onStalk g hx v) := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  rw [onStalk_germ _ i hv, onStalk_germ g i hv, onStalk_germ k i hv, onSections_comp]

theorem onStalk_id (v : moduleStalk L x) :
    onStalk (𝟙 (restrict U L)) hx v = v := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  rw [onStalk_germ _ i hv, onSections_id]

theorem onStalk_global (f : L ⟶ M) (v : moduleStalk L x) :
    onStalk ((resF U _).map f) hx v = moduleStalkMap x f v := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  rw [onStalk_germ _ i hv, onSections_global, moduleStalkMap_germ]

theorem bijective_onStalk (e : restrict U L ≅ restrict U M) :
    Bijective (onStalk e.hom hx) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨onStalk e.inv hx,fun v ↦ ?_,fun v ↦ ?_⟩
  · rw [← onStalk_comp, e.hom_inv_id, onStalk_id]
  · rw [← onStalk_comp, e.inv_hom_id, onStalk_id]

end OpenImage

end ComplexGeometry
