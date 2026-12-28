module

public import ComplexGeometry.Surface.Elliptic.Canonical.PowerEvaluation
public import ComplexGeometry.LineBundle.Picard.Order

/-!
# Canonical order and geometric multiple fibres
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

  (hs : Surjective p)
  {κ : Type*} {R : LineCocycle ℂ B κ} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

local notation "A" => R.homLine (canonicalLine ℂ B)
local notation "Q" => multipleFibreCorrection hp hs

include hc hg hm ρ

/-- Order of the canonical line. The convention for infinite order is
zero on both sides. -/
theorem LineCocycle.elliptic_canonicalOrder :
    canonicalOrder E X = commonDenominator Q * orderOf (clearedLine A Q).picardClass := by
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  obtain ⟨φ,_,_,hQ,_⟩ := elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs
  have hpr := hp.continuous.isProperMap
  have hconn (b : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc b).isConnected
  have hf : ∀ b, HasFibreRatioAt hp (evaluationHom hp φ.hom) b (Q b) :=
    fun b ↦ (hQ b).hasFibreRatioAt
  have ho := orderOf_of_connected_general_fibres e hp hpr
    (Filter.Eventually.of_forall hconn) φ hf
  rwa [orderOf_canonicalLine,ite_eq_left hQ] at ho

theorem LineCocycle.elliptic_canonicalOrder_lcm :
    canonicalOrder E X = (finite_multipleFibreValues hp hs).toFinset.lcm
      (fibreMultiplicity hp hs) * orderOf (clearedLine A Q).picardClass := by
  rw [elliptic_canonicalOrder hp e c hd hc hg hm hs ρ,commonDenominator_multipleFibreCorrection]

omit ρ in
theorem fibreMultiplicity_dvd_canonicalOrder_of_elliptic (b : B) :
    fibreMultiplicity hp hs b ∣ canonicalOrder E X := by
  obtain ⟨R,⟨ρ⟩⟩ := exists_firstImageLine_of_genus_one hp hp.continuous.isProperMap e c hd hc hg
  rw [elliptic_canonicalOrder hp e c hd hc hg hm hs ρ]
  exact ((commonDenominator_multipleFibreCorrection_dvd_iff hp hs _).mp dvd_rfl b).trans
    (Nat.dvd_mul_right _ _)

end ComplexGeometry
