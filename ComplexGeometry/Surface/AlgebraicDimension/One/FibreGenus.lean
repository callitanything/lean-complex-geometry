module

public import ComplexGeometry.Surface.AlgebraicDimension.FibreProportionality
public import ComplexGeometry.Surface.AlgebraicDimension.PencilIntersection
public import ComplexGeometry.Surface.Fibration.Divisor.ProperFibreGenus
public import ComplexGeometry.Surface.Fibration.Intersection.FibreNumericalClass

/-!
# Genus of the fibres on a surface of algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1)

variable (hc : ∀ y, IsConnected (p ⁻¹' {y})) (d : finrank ℂ E = 2)

include d hc ha

/-- The entire fibre divisor is numerically trivial, including its
multiplicities. Its reduced components need not be numerically trivial. -/
theorem degree_fibre_eq_zero_of_algebraicDimension_le_one {κ : Type*} (K : LineCocycle E X κ) :
    (isCompactDivisor_of_connected_fibres hp b hp.continuous.isProperMap hc).degree d K = 0 := by
  have D := isCompactDivisor_of_connected_fibres hp b hp.continuous.isProperMap hc
  let := infinite_curve B
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨x,hx⟩ := (hc c).nonempty
  have he := D.fibre_self_intersection hp b d
  rw [D.degree_eq_intersectionNumber] at he ⊢
  refine D.intersectionNumber_eq_zero_of_proportional d ?_ he.ge K
  intro j μ M w hw r
  exact proportional_on_fibre_of_algebraicDimension_le_one hp b ha
    ⟨x,(show p x = c from hx).trans_ne hc'⟩ (IsCompactDivisor.irreducible j)
    (fun y hy ↦ (fibreDivisorSection_zero_iff hp b y).mp (IsCompactDivisor.component_zero j hy))
    hw r

theorem arithmeticGenus_fibre_eq_one_of_algebraicDimension_le_one :
    arithmeticGenus (fibreDivisorSection hp b) = 1 := by
  have D := isCompactDivisor_of_connected_fibres hp b hp.continuous.isProperMap hc
  have he := D.fibre_arithmeticGenus hp b d
  rw [degree_fibre_eq_zero_of_algebraicDimension_le_one hp b ha hc d] at he
  omega

omit d in
theorem genus_regularFibre_eq_one_of_algebraicDimension_le_one
    (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e hp b hd).genus = 1 := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have he := arithmeticGenus_fibre_eq_one_of_algebraicDimension_le_one hp b ha hc hdim
  rw [arithmeticGenus_fibre_of_one_regularFibre hp b hp.continuous.isProperMap e b hd (hc b)] at he
  omega

end ComplexGeometry
