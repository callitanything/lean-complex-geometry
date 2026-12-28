module

public import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine

/-!
# Arithmetic genus of every fibre of a proper surface fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open Module LineCocycle

include hpr hc d in
theorem arithmeticGenus_fibre_eq_of_proper (c : B) :
    arithmeticGenus (fibreDivisorSection hp b) = arithmeticGenus (fibreDivisorSection hp c) := by
  rw [arithmeticGenus_eq_finrank_fibre hp b hpr hc d,
    arithmeticGenus_eq_finrank_fibre hp c hpr hc d,
    finrank_divisorStructure_fibre_eq_of_proper hp b hpr hc d c]

variable [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hconn : IsConnected (p ⁻¹' {c}))

include hpr hconn

theorem arithmeticGenus_fibre_of_one_regularFibre :
    arithmeticGenus (fibreDivisorSection hp b) = ((regularFibreAtlas e hp c hd).genus : ℤ) := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (y : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hconn y).isConnected
  rw [arithmeticGenus_eq_finrank_fibre hp b hpr ha hdim,
    finrank_divisorStructure_of_one_regularFibre hp hpr e c hd hconn b]

theorem genus_regularFibre_eq_of_proper
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e hp b hb).genus = (regularFibreAtlas e hp c hd).genus :=
  (finrank_divisorStructure_regular hp b e hb).symm.trans
    (finrank_divisorStructure_of_one_regularFibre hp hpr e c hd hconn b)

end ComplexGeometry
