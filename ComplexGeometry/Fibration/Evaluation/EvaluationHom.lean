module

public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen

/-!
# Recovering a multiplier from its action on base frames

Linearity on intersections expresses the image of a section as
a scalar times the pullback. The local frame criterion then proves
holomorphicity of the multiplier.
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

/-- Value of the induced map in the preferred frames at $p(x)$ and $x$. -/
def directScalar (x : M) : ℂ :=
  (directApp hp f (A.domain (A.indexAt (p x)))
    (A.localFrame (le_refl (A.domain (A.indexAt (p x)))))).val ⟨x, A.mem_domain (p x)⟩

theorem directApp_apply {U : Opens B} (s : A.sectionsOn U) (x : fiberTube hp.continuous U) :
    (directApp hp f U s).val x =
      directScalar hp f x.val * s.val (tubeProjection hp.continuous U x) := by
  let i := A.indexAt (p x.val)
  let W : Opens B := U ⊓ A.domain i
  let y : W := ⟨p x.val, x.property, A.mem_domain (p x.val)⟩
  let z : fiberTube hp.continuous W := ⟨x.val, y.property⟩
  let t := A.restrictSections (inf_le_left : W ≤ U) s
  let frame := A.localFrame (inf_le_right : W ≤ A.domain i)
  let g := A.localCoeffEquiv (inf_le_right : W ≤ A.domain i) t
  have hr : g • frame = t := (A.localCoeffEquiv (inf_le_right : W ≤ A.domain i)).symm_apply_apply t
  have he := congrFun (congrArg Subtype.val (directApp_smul hp f W g frame)) z
  rw [hr] at he
  have hu := congrFun (congrArg Subtype.val (restrict_directApp hp f (inf_le_left : W ≤ U) s)) z
  have hf := congrFun (congrArg Subtype.val
    (restrict_directApp hp f (inf_le_right : W ≤ A.domain i) (A.localFrame le_rfl))) z
  have hg : g y = s.val (tubeProjection hp.continuous U x) := by
    rw [show g = A.localCoeffEquiv (inf_le_right : W ≤ A.domain i) t from rfl,
      A.localCoeffEquiv_apply]
    change A.factor (A.indexAt (p x.val)) (A.indexAt (p x.val)) (p x.val) *
      s.val (tubeProjection hp.continuous U x) = _
    rw [A.self _ _ (A.mem_domain (p x.val)), one_mul]
  change (directApp hp f U s).val x = (directApp hp f W t).val z at hu
  change directScalar hp f x.val = (directApp hp f W frame).val z at hf
  change (directApp hp f W t).val z = g y * (directApp hp f W frame).val z at he
  rw [← hu, ← hf, hg] at he
  exact he.trans (mul_comm _ _)

theorem directScalar_mem :
    directScalar hp f ∈ ((A.pullback hp).homLine K).sections := by
  apply ((A.pullback hp).mem_hom_iff_localFrame K).mpr
  intro i
  have he : (fun y : (A.pullback hp).domain i ↦ directScalar hp f y.val *
      ((A.pullback hp).localFrame (le_refl ((A.pullback hp).domain i))).val y) =
      (directApp hp f (A.domain i) (A.localFrame le_rfl)).val := by
    funext y
    have hh := directApp_apply hp f (A.localFrame (le_refl (A.domain i))) y
    rw [(A.pullback hp).localFrame_apply]
    rw [localFrame_apply] at hh
    change (directApp hp f (A.domain i) (A.localFrame le_rfl)).val y =
      directScalar hp f y.val * A.factor i (A.indexAt (p y.val)) (p y.val) at hh
    exact hh.symm
  rw [he]
  exact (directApp hp f (A.domain i) (A.localFrame le_rfl)).property

/-- Evaluate the sheaf map on pullbacks of local generators. -/
def evaluationHom : (A.pullback hp).Hom K :=
  ⟨directScalar hp f, directScalar_mem hp f⟩

theorem evaluationHom_mapOn_pullbackOn (U : Opens B) (s : A.sectionsOn U) :
    (evaluationHom hp f).mapOn (fiberTube hp.continuous U) (A.pullbackOn hp U s) =
      directApp hp f U s := by
  apply Subtype.ext
  funext x
  exact (directApp_apply hp f s x).symm

end ComplexGeometry.LineCocycle
