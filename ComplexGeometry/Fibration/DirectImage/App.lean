module

public import ComplexGeometry.LineBundle.Projection.PushforwardComparison
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.LineBundle.Sheaf.FullFaithful

/-!
# Evaluating a module map into a direct image

Keep track of the scalar action on tubes and the restriction maps.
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

variable (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf)

def directApp (U : Opens B) (s : A.sectionsOn U) :
    K.sectionsOn (fiberTube hp.continuous U) :=
  f.val.app (op U) s

theorem directApp_smul (U : Opens B) (g : HolomorphicFunction F U) (s : A.sectionsOn U) :
    directApp hp f U (g • s) =
      holomorphicPullback (contMDiff_tubeProjection hp U) g • directApp hp f U s := by
  let g' : (holomorphicStructureSheaf F B).obj.obj (op U) := g
  let s' : A.moduleSheaf.val.obj (op U) := s
  have he := (f.val.app (op U)).hom.map_smul g' s'
  exact he

theorem restrict_directApp {U V : Opens B} (i : U ≤ V) (s : A.sectionsOn V) :
    K.restrictSections (show fiberTube hp.continuous U ≤ fiberTube hp.continuous V
      from fun _ h ↦ i h) (directApp hp f V s) =
      directApp hp f U (A.restrictSections i s) := by
  have he := ConcreteCategory.congr_hom (f.val.naturality (homOfLE i).op) s
  exact he.symm

theorem directMap_ext {f g : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf}
    (h : ∀ U (s : A.sectionsOn U), directApp hp f U s = directApp hp g U s) :
    f = g := by
  ext U s
  exact h (unop U) s

theorem bijective_directApp_of_iso (e : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf) (U : Opens B) :
    Bijective (directApp hp e.hom U) := by
  have hleft (s : A.sectionsOn U) :
      e.inv.val.app (op U) (e.hom.val.app (op U) s) = s := by
    have hh := congrArg (fun f : A.moduleSheaf ⟶ A.moduleSheaf ↦ f.val.app (op U) s) e.hom_inv_id
    exact hh
  have hright (s : K.sectionsOn (fiberTube hp.continuous U)) :
      e.hom.val.app (op U) (e.inv.val.app (op U) s) = s := by
    have hh := congrArg (fun f : (holomorphicPushforward hp).obj K.moduleSheaf ⟶
      (holomorphicPushforward hp).obj K.moduleSheaf ↦ f.val.app (op U) s) e.inv_hom_id
    exact hh
  constructor
  · intro x y he
    change e.hom.val.app (op U) x = e.hom.val.app (op U) y at he
    exact (hleft x).symm.trans ((congrArg (fun s ↦ e.inv.val.app (op U) s) he).trans (hleft y))
  · intro s
    exact ⟨e.inv.val.app (op U) s, hright s⟩

end ComplexGeometry.LineCocycle
