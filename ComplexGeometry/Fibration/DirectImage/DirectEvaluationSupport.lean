module

import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Fibration.DirectImage.RankOne.GenericDirectLine

/-!
# Splitting a line bundle trivial over the general fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} (hpr : IsProperMap p)
  [T2Space M] [PreconnectedSpace M]
  {S : Set B} (hc : IsClosed S) (hS : IsDiscrete S)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))
  (ht : ∀ b, ∀ hb : b ∉ S, L.IsTrivialOnRegularFiber e hp b (hd b hb))

include hc hS hconn ht hpr in
theorem exists_effective_factor_off_discrete (hn : Sᶜ.Nonempty) :
    ∃ (A : LineCocycle ℂ B B) (K : LineCocycle E M (B × ι)) (v : K.sections),
      v ≠ 0 ∧ (∀ x, v.val x = 0 → p x ∈ S) ∧
      L.picardClass = (A.pullback hp).picardClass * K.picardClass := by
  have hr : ∀ b, ∀ hb : b ∉ S,
      regularFiberSectionDimension hp L b (hd b hb) = 1 := by
    intro b hb
    exact (ht b hb).dimension_eq_one e hp (hpr.isCompact_preimage isCompact_singleton) (hconn b hb)
  obtain ⟨A, ⟨φ⟩⟩ := exists_directImageLine_off_discrete hp hpr hc hS hd hr
  let v := evaluationHom hp φ.hom
  have hne : ∀ x, p x ∉ S → v.val x ≠ 0 := by
    intro x hx
    exact evaluationHom_ne_zero_of_trivial_restriction e hp hpr φ (p x)
      (hd (p x) hx) (hconn (p x) hx).isPreconnected (ht (p x) hx) x rfl
  refine ⟨A, (A.pullback hp).homLine L, v, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hn
    obtain ⟨x, hx⟩ := (hconn b hb).nonempty
    have hxb : p x = b := hx
    have hnx := hne x (hxb.symm ▸ hb)
    intro hv
    apply hnx
    rw [hv]
    rfl
  · intro x hx
    by_contra hn
    exact hne x hn hx
  · simp [homLine, picardClass_tensor, picardClass_dual]

end LineCocycle

end ComplexGeometry
