module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveCorrection
import ComplexGeometry.Surface.Elliptic.Canonical.Plurigenera
import ComplexGeometry.Surface.Fibration.Divisor.RegularGenus
import ComplexGeometry.Fibration.DirectImage.Change
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Fiberwise evaluation for any presentation of the canonical image
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

open CategoryTheory Module

include hc hg hm

theorem isPrimitiveCorrection_evaluationHom {ι : Type*} {A : LineCocycle ℂ B ι}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) :
    IsPrimitiveCorrection hp hs (evaluationHom hp φ.hom) := by
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
  have hS : S.Finite := finite_criticalValues_curve hp hp.continuous.isClosedMap
  have hr : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    fun b hb x hx ↦ Classical.byContradiction fun hn ↦ hb ⟨x,hn,hx⟩
  obtain ⟨C,γ,_,_,_,_,hfac,_⟩ := exists_elliptic_formula hp e hS hr
    (fun b _ ↦ (isPathConnected_fiber_of_one_regularFiber hp hp.continuous.isProperMap hd hc b).isConnected)
    (fun b hb ↦ (genus_regularFiber_eq hp b e c hd hc (hr b hb)).trans hg) hm
  have h : IsPrimitiveCorrection hp hs (evaluationHom hp γ.hom) := by
    intro b
    let D := IsCompactDivisor.of_surjective_fiber hp b hs
    let := D.finite.fintype
    obtain ⟨f,he,hf⟩ := (hfac b D).2
    exact ⟨f,he,fun x hx hz ↦ (hf x hz).2 hx⟩
  let u := (isoOfModuleIso (φ ≪≫ γ.symm)).pullback hp
  let ψ : ((C.pullback hp).homLine (canonicalLine E X)).Iso
      ((A.pullback hp).homLine (canonicalLine E X)) :=
    (u.symm.power (-1)).tensor (LineCocycle.Iso.refl _)
  have he : ψ.sectionsEquiv (evaluationHom hp γ.hom) = evaluationHom hp φ.hom := by
    rw [← evaluationHom_change hp γ φ]
    apply Subtype.ext
    funext x
    change ((u.hom.val x)⁻¹ ^ (-1 : ℤ) * 1) * (evaluationHom hp γ.hom).val x =
      (evaluationHom hp γ.hom).val x * u.hom.val x
    rw [zpow_neg,zpow_one,inv_inv,mul_one,mul_comm]
  rw [← he]
  exact h.map ψ

end ComplexGeometry
