module

public import ComplexGeometry.Fibration.DirectImage.Criterion
public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio

/-!
# Which tensor decompositions give the direct image?

The comparison has a prescribed action on sections. Strict inequality
excludes a whole fiber even when a component is a multiple component.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}
  {ν : Type*} {L : LineCocycle E M ν} {u : L.sections}
  (φ : ((A.pullback hp).tensor L).Iso K)
  {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))

include e ho hs hpr hconn h in
theorem isIso_directMap_tensor_iff :
    IsIso (directMap hp (show (A.pullback hp).Hom K from φ.toHomLine.sectionsEquiv u)) ↔
      ∀ b, q b < 1 := by
  apply isIso_directMap_iff_fiberRatio_lt_one e hp ho hs hpr hconn
  intro b
  exact (h b).map_iso φ.toHomLine

variable (hq : ∀ b, q b < 1)

def normalizedDirectImageIso : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf :=
  letI := (isIso_directMap_tensor_iff e hp ho hs hpr hconn φ h).mpr hq
  asIso (directMap hp (show (A.pullback hp).Hom K from φ.toHomLine.sectionsEquiv u))

theorem normalizedDirectImageIso_apply {U : Opens B} (s : A.sectionsOn U)
    (x : fiberTube hp.continuous U) :
    (show K.sectionsOn (fiberTube hp.continuous U) from
      (normalizedDirectImageIso e hp ho hs hpr hconn φ h hq).hom.val.app (op U) s).val x =
        φ.hom.val x.val * (s.val (tubeProjection hp.continuous U x) * u.val x.val) := by
  change (show K.sectionsOn (fiberTube hp.continuous U) from
    (directMap hp (show (A.pullback hp).Hom K from φ.toHomLine.sectionsEquiv u)).val.app (op U) s).val x = _
  rw [directMap_apply, Iso.sectionsEquiv_apply, Iso.toHomLine_apply]
  ring

end ComplexGeometry.LineCocycle
