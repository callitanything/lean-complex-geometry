module

public import ComplexGeometry.Fibration.DirectImage.RankOne.GenericDirectLine
public import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# A line bundle trivial on every fibre of a proper submersion to a curve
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
  [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b})) {L : LineCocycle E M ι}

include hpr hc in
theorem exists_iso_pullback_of_trivialOnFibres
    (ht : ∀ b, L.IsTrivialOnRegularFibre e hp b (fun x _ ↦ hd x)) :
    ∃ A : LineCocycle ℂ B B, Nonempty ((A.pullback hp).Iso L) := by
  obtain ⟨A, ⟨φ⟩⟩ := exists_directImageLine_of_regular_rank_one e hp hpr
    (fun b hreg ↦ (ht b).dimension_eq_one e hp
      (hpr.isCompact_preimage isCompact_singleton) (hc b))
  refine ⟨A, ⟨⟨evaluationHom hp φ.hom, ?_⟩⟩⟩
  intro x
  exact evaluationHom_ne_zero_of_trivial_restriction e hp hpr φ (p x)
    (fun y _ ↦ hd y) (hc (p x)).isPreconnected (ht (p x)) x rfl

end LineCocycle

end ComplexGeometry
