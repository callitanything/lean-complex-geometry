module

import ComplexGeometry.Fibration.FiberCover.FiberComponent
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.FiberCover.FiberRoot
import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume

/-!
# Canonical roots on an actual regular fiber in a tube

Choose a connected component of the root cover of the tube. Its
preimage of a fiber is identified with a component over that fiber
when the preimage is connected.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

variable {U : Opens B} (c : U)
  {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

variable [T2Space M] [ConnectedSpace (fiberTube hp.continuous U)]
  [ConnectedSpace ↥(p ⁻¹' {c.val})]

include a in
theorem exists_regularFiber_component
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    ∃ z : CanonicalRoot.FiberRoot e (contMDiff_fiberToTube hp c A.contMDiff_val) (contMDiff_tubeProjection hp U)
      (tubeProjection_fiberToTube hp c)
      (fun x ↦ injective_mfderiv_fiberToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x))
      (fun x ↦ surjective_mfderiv_tubeProjection hp _ (hd x.val)) s hn hs,
      z.componentGroup = a.componentGroup ∧
      ∃ g : z.component ≃ₜ ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}),
        (∀ y, (a.componentBase (g y).val).val = (z.componentBase y).val) ∧
        ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun y ↦ (g y).val) := by
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let hi := contMDiff_fiberToTube hp c A.contMDiff_val
  let hp' := contMDiff_tubeProjection hp U
  let hc := tubeProjection_fiberToTube hp c
  let hinj := fun x ↦ injective_mfderiv_fiberToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x)
  let hsur := fun (x : ↥(p ⁻¹' {c.val})) ↦ surjective_mfderiv_tubeProjection hp (fiberToTube hp c x) (hd x.val)
  have heq : a.componentBase ⁻¹' range (fiberToTube hp c) =
      (tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c} := by
    rw [range_fiberToTube, Set.preimage_comp]
  have hconn' : IsPreconnected (a.componentBase ⁻¹' range (fiberToTube hp c)) := by
    rw [heq]
    exact hconn
  obtain ⟨z, hz, _⟩ := CanonicalRoot.exists_fromFiber_mem_component e hi hp' hc hinj hsur a
    (Classical.choice inferInstance)
  let h := CanonicalRoot.fiberComponentHomeomorph e hi hp' hc hinj hsur a z
    (isEmbedding_fiberToTube hp c) hz hconn'
  let g := h.trans (Homeomorph.setCongr heq)
  refine ⟨z, CanonicalRoot.componentGroup_fromFiber e hi hp' hc hinj hsur a z
    (isEmbedding_fiberToTube hp c) hz hconn', g, ?_, ?_⟩
  · intro y
    exact congrArg Subtype.val (CanonicalRoot.fiberComponentHomeomorph_base e hi hp' hc hinj hsur a z
      (isEmbedding_fiberToTube hp c) hz hconn' y)
  · exact CanonicalRoot.contMDiff_fiberComponentInclusion e hi hp' hc hinj hsur a z
      (isEmbedding_fiberToTube hp c) hz hconn'

theorem fiberOrder_eq_card_componentGroup [CompactSpace ↥(p ⁻¹' {c.val})]
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    fiberOrder e hp hd c.val = Nat.card a.componentGroup := by
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  obtain ⟨z, hz, _⟩ := exists_regularFiber_component e hp hd c a hconn
  change canonicalOrder F ↥(p ⁻¹' {c.val}) = Nat.card a.componentGroup
  rw [← hz]
  exact z.card_componentGroup_eq_canonicalOrder.symm

end ComplexGeometry
