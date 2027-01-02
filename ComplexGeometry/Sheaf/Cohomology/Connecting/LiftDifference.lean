module

public import ComplexGeometry.Sheaf.Stalk.StalkEvaluationExtension
public import ComplexGeometry.Sheaf.Stalk.StalkSection
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Holomorphicity of the difference of two lifts with the same image germ
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer
open LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

variable {v w : ∀ y, moduleStalk J y}

theorem IsStalkSectionAt.sub (hv : IsStalkSectionAt v x) (hw : IsStalkSectionAt w x) :
    IsStalkSectionAt (fun y ↦ v y - w y) x := by
  obtain ⟨U,hu,a,ha⟩ := hv
  obtain ⟨V,hv,b,hb⟩ := hw
  refine ⟨U ⊓ V,⟨hu,hv⟩,rst J inf_le_left a - rst J inf_le_right b,fun y hy ↦ ?_⟩
  erw [map_sub,moduleGerm_res,moduleGerm_res,ha,hb]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J) [Mono f]

/-- On a local section in the image at the given stalk, the extension of
evaluation gives a holomorphic function near that point. -/
theorem IsStalkSectionAt.contMDiffAt_of_range (hv : IsStalkSectionAt v x)
    (hr : v x ∈ Set.range (moduleStalkMap x f)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ stalkEvaluationExtension f y (v y)) x := by
  obtain ⟨z,hz⟩ := hr
  obtain ⟨U,_,hu,t,rfl⟩ := exists_moduleGerm z (Opens.mem_top x)
  let g : HolomorphicFunction E U := t
  let a := action f U t
  have h : sectionFamily J a x = v x := by
    rw [sectionFamily_apply a hu]
    exact (moduleStalkMap_germ f hu t).symm.trans hz
  have he := hv.eventuallyEq (isStalkSectionAt_sectionFamily a hu) h.symm
  apply (holomorphicGerms.contMDiffAt_extend g hu).congr_of_eventuallyEq
  filter_upwards [he,U.isOpen.mem_nhds hu] with y hy hy'
  rw [hy,sectionFamily_apply a hy',holomorphicGerms.extend_apply g hy']
  exact stalkEvaluationExtension_germ f hy' g

theorem contMDiffAt_stalkEvaluationExtension_sub
    {g : J ⟶ Q} {h : f ≫ g = 0} (hs : (ShortComplex.mk f g h).Exact)
    (hv : IsStalkSectionAt v x) (hw : IsStalkSectionAt w x)
    (he : moduleStalkMap x g (v x) = moduleStalkMap x g (w x)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun y ↦ stalkEvaluationExtension f y (v y) - stalkEvaluationExtension f y (w y)) x := by
  have hr : v x - w x ∈ Set.range (moduleStalkMap x f) :=
    (exact_moduleStalkMap x _ hs (v x - w x)).mp ((map_sub (moduleStalkMap x g) _ _).trans
      (sub_eq_zero.mpr he))
  simpa only [map_sub] using IsStalkSectionAt.contMDiffAt_of_range f (hv.sub hw) hr

end ComplexGeometry
