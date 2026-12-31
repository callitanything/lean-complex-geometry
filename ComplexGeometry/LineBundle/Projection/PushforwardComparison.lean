module

public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.Sheaf.Function.Structure
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Isomorphism of direct images induced by a holomorphic line map

A comparison that is bijective on sections over tubes gives an
isomorphism over the structure sheaf of the base.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {κ : Type*} {K : LineCocycle E M κ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {B : Type} [TopologicalSpace B] [ChartedSpace F B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  (a : L.Hom K) (ha : ∀ U : Opens B, Bijective (a.mapOn (fiberTube hp.continuous U)))

def Hom.pushforwardEquivOn (U : Opens B) :
    ((holomorphicPushforward hp).obj L.moduleSheaf).val.obj (op U) ≃ₗ[
      (holomorphicStructureSheaf F B).obj.obj (op U)]
      ((holomorphicPushforward hp).obj K.moduleSheaf).val.obj (op U) :=
  LinearEquiv.ofBijective
    (show
      ((holomorphicPushforward hp).obj L.moduleSheaf).val.obj (op U) →ₗ[
        (holomorphicStructureSheaf F B).obj.obj (op U)]
        ((holomorphicPushforward hp).obj K.moduleSheaf).val.obj (op U) from
    { toFun := fun s ↦ a.mapOn (fiberTube hp.continuous U) s
      map_add' := by
        intro s t
        exact (a.mapOn (fiberTube hp.continuous U)).map_add s t
      map_smul' := by
        intro r s
        let g : HolomorphicFunction F U := r
        apply Subtype.ext
        funext x
        change a.val x.val * (g (tubeProjection hp.continuous U x) * s.val x) =
          g (tubeProjection hp.continuous U x) * (a.val x.val * s.val x)
        ring
    })
    (by exact ha U)

def Hom.pushforwardIso :
    (holomorphicPushforward hp).obj L.moduleSheaf ≅
      (holomorphicPushforward hp).obj K.moduleSheaf :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (a.pushforwardEquivOn hp ha (unop U)).toModuleIso) (by
        intro U V i
        ext s
        rfl
      ))

theorem Hom.pushforwardIso_hom_app (U : Opens B) (s : L.sectionsOn (fiberTube hp.continuous U)) :
    (show K.sectionsOn (fiberTube hp.continuous U) from
      (a.pushforwardIso hp ha).hom.val.app (op U) s) =
      a.mapOn (fiberTube hp.continuous U) s := by
  change (((SheafOfModules.forget _).map
    (a.pushforwardIso hp ha).hom).app (op U) s) = _
  simp only [Hom.pushforwardIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry.LineCocycle
