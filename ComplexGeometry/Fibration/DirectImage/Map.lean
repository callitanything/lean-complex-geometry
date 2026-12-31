module

public import ComplexGeometry.LineBundle.Projection.PushforwardComparison
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.LineBundle.Sheaf.FullFaithful

/-!
# From a homomorphism on a pulled back line to a direct image map

The formula sends a base section to its pullback multiplied by the
given homomorphism. It uses the base ring on each tube.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E M κ}

variable (a : (A.pullback hp).Hom K)

def directMapOn (U : Opens B) :
    A.moduleSheaf.val.obj (op U) →ₗ[(holomorphicStructureSheaf F B).obj.obj (op U)]
      ((holomorphicPushforward hp).obj K.moduleSheaf).val.obj (op U) where
  toFun s := a.mapOn (fiberTube hp.continuous U) (A.pullbackOn hp U s)
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    change a.val x.val * (s.val (tubeProjection hp.continuous U x) + t.val (tubeProjection hp.continuous U x)) =
      a.val x.val * s.val (tubeProjection hp.continuous U x) + a.val x.val * t.val (tubeProjection hp.continuous U x)
    ring
  map_smul' := by
    intro r s
    let g : HolomorphicFunction F U := r
    apply Subtype.ext
    funext x
    change a.val x.val * (g (tubeProjection hp.continuous U x) * s.val (tubeProjection hp.continuous U x)) =
      g (tubeProjection hp.continuous U x) * (a.val x.val * s.val (tubeProjection hp.continuous U x))
    ring

def directMap : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf where
  val :=
    { app := fun U ↦
        show A.moduleSheaf.val.obj U ⟶ ((holomorphicPushforward hp).obj K.moduleSheaf).val.obj U from
          ModuleCat.homEquiv.symm (directMapOn hp a (unop U))
      naturality := by
        intro U V i
        ext s
        apply Subtype.ext
        rfl
    }

theorem directMap_app (U : Opens B) (s : A.sectionsOn U) :
    (show K.sectionsOn (fiberTube hp.continuous U) from
      (directMap hp a).val.app (op U) s) =
      a.mapOn (fiberTube hp.continuous U) (A.pullbackOn hp U s) := by
  rfl

theorem directMap_apply {U : Opens B} (s : A.sectionsOn U) (x : fiberTube hp.continuous U) :
    (show K.sectionsOn (fiberTube hp.continuous U) from
      (directMap hp a).val.app (op U) s).val x =
      a.val x.val * s.val (tubeProjection hp.continuous U x) := by
  rw [directMap_app]
  rfl

end ComplexGeometry.LineCocycle
