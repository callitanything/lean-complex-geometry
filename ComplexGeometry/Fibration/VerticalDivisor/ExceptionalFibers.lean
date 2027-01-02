module

import ComplexGeometry.Fibration.DirectImage.RankOne.GenericPowerImage
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
import ComplexGeometry.Fibration.Evaluation.Ratio.RatioSupport

/-!
# Support over a specified exceptional set

The section can vanish on the whole reduced fiber without containing
the whole fiber with multiplicities. The conclusion records both support and whole-fiber order.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  {S : Set B} (hc : IsClosed S) (hS : IsDiscrete S)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))
  (ht : ∀ b, ∀ hb : b ∉ S, L.IsTrivialOnRegularFiber e hp b (hd b hb))

include hc hS hconn ht hpr in
theorem exists_roundedLine_off_discrete [SigmaCompactSpace B] :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧
        (∀ b, HasVerticalOrderAt hp (evaluationHom hp φ.hom) b 0) ∧
        (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
        (∀ b ∉ S, Q b = 0) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
          (holomorphicPushforward hp).obj (L.power k).moduleSheaf) ∧
          Module.finrank ℂ (L.power k).sections = Module.finrank ℂ (roundedLine A Q k).sections := by
  have hgeneric : ∀ᶠ b in Filter.codiscrete B,
      ∃ hd' : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
        IsConnected (p ⁻¹' {b}) ∧ L.IsTrivialOnRegularFiber e hp b hd' := by
    have hn : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hc, hS⟩
    filter_upwards [hn] with b hb
    change b ∉ S at hb
    exact ⟨hd b hb, hconn b hb, ht b hb⟩
  obtain ⟨A, φ, Q, hQ, hbound, horder, himage⟩ :=
    exists_roundedLine_of_trivial_restriction e hp hpr hgeneric
  have hne : ∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0 := by
    intro x hx
    exact evaluationHom_ne_zero_of_trivial_restriction e hp hpr φ (p x)
      (hd (p x) hx) (hconn (p x) hx).isPreconnected (ht (p x) hx) x rfl
  refine ⟨A, φ, Q, hQ, hbound, horder, hne, ?_, himage⟩
  intro b hb
  obtain ⟨x, hx⟩ := (hconn b hb).nonempty
  have hxb : p x = b := by simpa using hx
  have hbr : b ∈ range p := ⟨x, hxb⟩
  apply ((hQ b).eq_zero_iff hbr).mpr
  exact ⟨x, hxb, hne x (by simpa [hxb] using hb)⟩

end ComplexGeometry.LineCocycle
