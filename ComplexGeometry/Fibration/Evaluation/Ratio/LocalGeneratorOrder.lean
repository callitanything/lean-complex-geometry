module

public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
import ComplexGeometry.LineBundle.Frame.FrameIso
import ComplexGeometry.Fibration.VerticalDivisor.UniqueWeights
public import ComplexGeometry.Divisor.Weight.WeightedOrder
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio

/-!
# Multiplicities of the image of a local frame

Reading a module map on a local frame gives the same orders as
restricting its evaluation section. No choice of a frame occurs in
the definition of the global orders.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E M κ}
  (f : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj K.moduleSheaf)
  {U : Opens B} {s : A.sectionsOn U} (hs : ∀ b, s.val b ≠ 0)

include hs

theorem exists_iso_directApp_of_frame :
    ∃ d : (((A.pullback hp).homLine K).restrict (fiberTube hp.continuous U)).Iso
        (K.restrict (fiberTube hp.continuous U)),
      d.sectionsEquiv (((A.pullback hp).homLine K).toOpen (fiberTube hp.continuous U)
        (evaluationHom hp f)) = directApp hp f U s := by
  let z := A.pullbackOn hp U s
  have hz : ∀ x, z.val x ≠ 0 := fun x ↦ hs (tubeProjection hp.continuous U x)
  refine ⟨evaluationAtFrameIso (K.restrict (fiberTube hp.continuous U)) hz, ?_⟩
  apply Subtype.ext
  funext x
  change (evaluationAtFrameIso (K.restrict (fiberTube hp.continuous U)) hz).hom.val x *
    (evaluationHom hp f).val x.val = (directApp hp f U s).val x
  rw [evaluationAtFrameIso_apply]
  exact (mul_comm _ _).trans (directApp_apply hp f s x).symm

variable {J : Type*} [Fintype J] {ν : J → Type*}
  {R : ∀ j, LineCocycle E (fiberTube hp.continuous U) (ν j)} {t : ∀ j, (R j).sections}
  {a m : J → ℕ}

theorem presents_directApp_iff :
    Presents R t a (directApp hp f U s) ↔
      Presents R t a (((A.pullback hp).homLine K).toOpen (fiberTube hp.continuous U)
        (evaluationHom hp f)) := by
  obtain ⟨d, hd⟩ := exists_iso_directApp_of_frame hp f hs
  constructor
  · intro hpresent
    have he : d.symm.sectionsEquiv (directApp hp f U s) =
        ((A.pullback hp).homLine K).toOpen (fiberTube hp.continuous U) (evaluationHom hp f) := by
      rw [← hd]
      change d.sectionsEquiv.symm (d.sectionsEquiv _) = _
      exact d.sectionsEquiv.symm_apply_apply _
    rw [← he]
    exact hpresent.map_iso d.symm
  · intro hpresent
    rw [← hd]
    exact hpresent.map_iso d

theorem eq_weights_directApp
    (hu : Presents R t a (((A.pullback hp).homLine K).toOpen (fiberTube hp.continuous U)
      (evaluationHom hp f)))
    (hv : Presents R t m (directApp hp f U s)) (ht : HasTransverseArcs R t) :
    a = m := by
  obtain ⟨d, hd⟩ := exists_iso_directApp_of_frame hp f hs
  exact hu.eq_weights_of_iso hv ht d hd

end ComplexGeometry.LineCocycle
