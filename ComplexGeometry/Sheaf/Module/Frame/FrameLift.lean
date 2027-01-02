module

public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Module.Frame.RestrictedFrame

/-!
# Lifting a frame along a map surjective at one stalk
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {P M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

theorem exists_frame_lift (f : P ⟶ M) (hx : x ∈ U)
    {s : HolomorphicModule.onOpen M U} (hs : HolomorphicModule.IsFrame M s)
    (hf : Surjective (moduleStalkMap x f)) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧
      ∃ a : Sec P V, HolomorphicModule.IsFrame M (U := V) (action f V a) := by
  obtain ⟨v,hv⟩ := hf (moduleGerm M hx s)
  obtain ⟨W,_,hw,t,rfl⟩ := exists_moduleGerm v hx
  rw [moduleStalkMap_germ] at hv
  obtain ⟨V,hb,i,j,he⟩ := moduleGerm_eq hv
  refine ⟨V,hb,j,rst P i t,?_⟩
  rw [action_res]
  change rst M i (action f W t) = rst M j s at he
  rw [he]
  exact hs.restrict j

theorem isFrame_map_iso (e : M ≅ N) {s : HolomorphicModule.onOpen M U}
    (hs : HolomorphicModule.IsFrame M s) :
    HolomorphicModule.IsFrame N (U := U) (action e.hom U s) := by
  intro V i
  let u := (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op V)).mapIso e
  have hb := (u.toLinearEquiv.bijective).comp (hs i)
  have he : (fun g : HolomorphicFunction E V ↦ g • HolomorphicModule.restrict N i
      (action e.hom U s)) = fun g ↦ action e.hom V (g • HolomorphicModule.restrict M i s) := by
    funext g
    let a : Coeff (holomorphicStructureSheaf E X) V := g
    exact (congrArg (a • ·) (action_res e.hom i s).symm).trans
      (map_smul (action e.hom V) a _).symm
  rw [he]
  exact hb

open holomorphicGerms
open scoped moduleStalk

theorem exists_smul_frameGerm [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] (hx : x ∈ U)
    {s : HolomorphicModule.onOpen M U} (hs : HolomorphicModule.IsFrame M s)
    (v : moduleStalk M x) :
    ∃ a : holomorphicGerms E x, a • moduleGerm M hx s = v := by
  obtain ⟨V,i,hv,t,rfl⟩ := exists_moduleGerm v hx
  refine ⟨ofOpen E hv (hs.coeff i t),?_⟩
  rw [← moduleGerm_res (A := M) i hv s,ofOpen_smul_moduleGerm]
  exact congrArg (moduleGerm M hv) (hs.coeff_smul_frame i t)

end OpenImage

end ComplexGeometry
