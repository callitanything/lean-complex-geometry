module

public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.LineBundle.Sheaf.HomSheaf

/-!
# The pullback and direct image correspondence for lines

No assumptions on the dimension, compactness or fibers of the
holomorphic map enter this comparison.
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

@[simp] theorem evaluationHom_directMap (a : (A.pullback hp).Hom K) :
    evaluationHom hp (directMap hp a) = a := by
  apply Subtype.ext
  funext x
  change directScalar hp (directMap hp a) x = a.val x
  unfold directScalar directApp
  rw [directMap_apply, localFrame_apply]
  change a.val x * A.factor (A.indexAt (p x)) (A.indexAt (p x)) (p x) = a.val x
  rw [A.self _ _ (A.mem_domain (p x)), mul_one]

@[simp] theorem directMap_evaluationHom (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf) :
    directMap hp (evaluationHom hp f) = f := by
  apply directMap_ext hp
  intro U s
  exact evaluationHom_mapOn_pullbackOn hp f U s

variable (A K) in
def directMapEquiv : (A.pullback hp).Hom K ≃ (A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf) where
  toFun := directMap hp
  invFun := evaluationHom hp
  left_inv := evaluationHom_directMap hp
  right_inv := directMap_evaluationHom hp

variable {ν : Type*} {C : LineCocycle F B ν}

theorem directMap_comp_pullback (a : (A.pullback hp).Hom K) (c : C.Hom A) :
    directMap hp (a.comp (c.pullback hp)) = c.moduleMap ≫ directMap hp a := by
  apply directMap_ext hp
  intro U s
  apply Subtype.ext
  funext x
  change (directApp hp (directMap hp (a.comp (c.pullback hp))) U s).val x =
    (directApp hp (directMap hp a) U (moduleApp c.moduleMap U s)).val x
  change (show K.sectionsOn (fiberTube hp.continuous U) from
    (directMap hp (a.comp (c.pullback hp))).val.app (op U) s).val x = _
  rw [directMap_apply]
  change a.val x.val * c.val (p x.val) * s.val (tubeProjection hp.continuous U x) =
    (directApp hp (directMap hp a) U (moduleApp c.moduleMap U s)).val x
  change _ = (show K.sectionsOn (fiberTube hp.continuous U) from
    (directMap hp a).val.app (op U) (moduleApp c.moduleMap U s)).val x
  rw [directMap_apply, moduleApp_moduleMap, Hom.mapOn_apply]
  change a.val x.val * c.val (p x.val) * s.val (tubeProjection hp.continuous U x) =
    a.val x.val * (c.val (p x.val) * s.val (tubeProjection hp.continuous U x))
  ring

theorem evaluationHom_comp_moduleMap (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf) (c : C.Hom A) :
    evaluationHom hp (c.moduleMap ≫ f) = (evaluationHom hp f).comp (c.pullback hp) := by
  apply (directMapEquiv hp C K).injective
  change directMap hp (evaluationHom hp (c.moduleMap ≫ f)) =
    directMap hp ((evaluationHom hp f).comp (c.pullback hp))
  rw [directMap_evaluationHom, directMap_comp_pullback, directMap_evaluationHom]

end ComplexGeometry.LineCocycle
