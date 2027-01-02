module
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.LineBundle.Exponential.AnalyticLogCochain

/-!
# Integral transition cocycles and their exponential line bundles
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {U : X → Opens X}

/-- The integer on an ordered overlap, with its inherent locally constant structure. -/
@[expose] def integralCechTransition (z : A (GX (TopCat.of X) ℤ) U 1) (i j : X) :
    LocallyConstant (meet (X := TopCat.of X) U ![i,j] : Opens X) ℤ  := ⟨(z ![i,j]).val, (z ![i,j]).property⟩

/-- Evaluation is the value of the original ordered cochain on the overlap. -/
@[simp] theorem integralCechTransition_apply (z : A (GX (TopCat.of X) ℤ) U 1) (i j : X)
    (x : (meet (X := TopCat.of X) U ![i,j] : Opens X)) :
    integralCechTransition z i j x = (z ![i,j]).val x := rfl

/-- Exponentiating a scaled integral cocycle gives a line with transition factor
from the first frame to the second equal to the exponential of the negative ordered logarithm. -/
theorem exists_line_of_scaled_integral_cocycle
    (hU : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (c : ℂ) :
    ∃ L : LineCocycle E X X,
      L.picardClass = PicardGroup.exponentialClass
        (c • integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))) ∧
      L.domain = U ∧ L.indexAt = id ∧
      ∀ i j (x : (meet (X := TopCat.of X) U ![i,j] : Opens X)),
        L.factor i j x = Complex.exp ((-c * (integralCechTransition z i j x : ℂ)) * period) := by
  classical
  let φ : ℤ →+ ℂ := c • (Int.castRingHom ℂ).toAddMonoidHom
  let f := constantToHolomorphic E X φ
  let v := cm U f 1 z
  have hv : d (holomorphicAdditiveSheaf E X) U 1 v = 0 := by
    dsimp [v]
    rw [d_cm,hz,map_zero]
  let L : LineCocycle E X X := {
    domain := U
    indexAt := id
    mem_domain := hU
    factor := fun i j x ↦ (Exp (HolomorphicCech.transition v j i x)).val
    regular := by
      intro i j
      change ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞
        (fun x ↦ Complex.exp (HolomorphicCech.transition v j i x * period)) _
      have ht : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (HolomorphicCech.transition v j i)
          (↑(U i) ∩ ↑(U j)) := (HolomorphicCech.regular_transition v j i).mono (by
            intro x hx; exact ⟨hx.2,hx.1⟩)
      have hexp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ Complex.exp (w * period)) :=
        ((Complex.contDiff_exp (𝕜 := ℂ)).comp
          ((contDiff_id : ContDiff ℂ ∞ (fun w : ℂ ↦ w)).mul contDiff_const)).contMDiff
      intro x hx
      exact hexp.contMDiffAt.comp_contMDiffWithinAt x (ht x hx)
    self := by
      intro i x hi
      have hh := HolomorphicCech.transition_add v hv i i i x hi hi hi
      have hzero : HolomorphicCech.transition v i i x = 0 := by linear_combination hh
      rw [hzero]
      change (Exp 0).val = 1
      rw [exp_zero]
      rfl
    comp := by
      intro i j k x hi hj hk
      have hh := HolomorphicCech.transition_add v hv k j i x hk hj hi
      change (Exp (HolomorphicCech.transition v k i x)).val =
        (Exp (HolomorphicCech.transition v k j x)).val *
          (Exp (HolomorphicCech.transition v j i x)).val
      rw [← Units.val_mul, ← exp_add, hh] }
  let w : L.LogAtlas := {
    U := U
    mem := hU
    le := fun _ ↦ le_rfl
    log := HolomorphicCech.transition v
    regular := HolomorphicCech.regular_transition v
    exp := fun _ _ _ _ _ ↦ rfl
    add := HolomorphicCech.transition_add v hv }
  have hvw : w.cochain = v := by
    funext t
    change (show HolomorphicFunction E (meet (X := TopCat.of X) U t : Opens X) from w.cochain t) =
      (show HolomorphicFunction E (meet (X := TopCat.of X) U t : Opens X) from v t)
    ext x
    exact HolomorphicCech.transition_apply v t x
  have hw : w.holomorphicClass =
      c • integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) := by
    change kappa (holomorphicAdditiveSheaf E X) 1 w.iSup_eq_top (cl w.cochain w.closed) = _
    have he : cl w.cochain w.closed = cl v hv := by simp only [hvw]
    rw [he]
    change kappa (holomorphicAdditiveSheaf E X) 1 _ (cl (cm U f 1 z) _) = _
    rw [← cl_cm, kappa_natural]
    exact constantHolomorphicClass_smul E X c (Int.castRingHom ℂ).toAddMonoidHom 1 _
  refine ⟨L,?_,rfl,rfl,?_⟩
  · rw [← hw,PicardGroup.exponentialClass_holomorphicClass]
  · intro i j x
    have hi : x.val ∈ U i := x.property 0
    have hj : x.val ∈ U j := x.property 1
    have hrev := w.reverse hi hj
    have hval := HolomorphicCech.transition_apply v ![i,j] x
    change HolomorphicCech.transition v i j x.val = _ at hval
    dsimp only [v] at hval
    rw [cm_apply,constantToHolomorphic_app] at hval
    change HolomorphicCech.transition v i j x.val = c * (integralCechTransition z i j x : ℂ) at hval
    change Complex.exp (HolomorphicCech.transition v j i x.val * period) = _
    change HolomorphicCech.transition v j i x.val = -HolomorphicCech.transition v i j x.val at hrev
    rw [hrev,hval]
    congr 1
    ring

end ComplexGeometry
