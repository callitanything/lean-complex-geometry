module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.DenominatorCases
import ComplexGeometry.Surface.Elliptic.KodairaDimension.GenusZero
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldDegree
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero
import ComplexGeometry.Surface.Elliptic.KodairaDimension.EllipticOrbifoldDegree
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
import ComplexGeometry.Surface.Elliptic.KodairaDimension.Plurigenera

/-!
# Multiplicity lists and exact canonical orders over a rational base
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
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)
  (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X)

local notation "ms" => multipleFiberList hp hs
local notation "χ" => structureEulerChar E X

include hc hg hm hb hχ

/-- All plurigenera on a genus zero base from the list, rounding
separately at each entry. -/
theorem plurigenus_eq_roundedOrbifoldDegree_of_elliptic (k : ℕ) :
    plurigenus E X k = (roundedOrbifoldDegree (χ).toNat ms k + 1).toNat := by
  have h : ((χ).toNat : ℤ) = 2 * (curveGenus B : ℤ) + χ := by omega
  have he := roundedDegree_eq_roundedOrbifoldDegree hp hs h k
  have hdeg : 2 * (curveGenus B : ℤ) - 2 + χ = χ - 2 := by omega
  rw [hdeg] at he
  rw [plurigenus_of_elliptic_genus_zero hp e c hd hc hg hm hs hb,he]

theorem kodairaDimension_eq_zero_iff_multipleFiberList :
    kodairaDimension E X = 0 ↔
      (χ = 2 ∧ ms = []) ∨ (χ = 1 ∧ ms = [2, 2]) ∨
      (χ = 0 ∧ (ms = [2,2,2,2] ∨ List.Perm ms [2, 3, 6] ∨
        List.Perm ms [2, 4, 4] ∨ ms = [3, 3, 3])) := by
  have h : 0 ≤ 2 * (curveGenus B : ℤ) + χ := by omega
  have he : 2 * (curveGenus B : ℤ) + χ = χ := by omega
  have hz := ellipticDegree_eq_zero_iff_of_nonneg hp hs h
  rw [he] at hz
  rw [← hz]
  refine ⟨ellipticDegree_eq_zero_of_kodairaDimension_zero hp e c hd hc hg hm hs,fun h₀ ↦ ?_⟩
  rw [kodairaDimension_of_elliptic_genus_zero hp e c hd hc hg hm hs hb]
  simp [h₀]

/-- The possible multiplicities and the exact order in each case.
No realization of a prescribed list is required. -/
theorem kodairaDimension_eq_zero_iff_elliptic_cases :
    kodairaDimension E X = 0 ↔
      (χ = 2 ∧ ms = [] ∧ canonicalOrder E X = 1) ∨
      (χ = 1 ∧ ms = [2, 2] ∧ canonicalOrder E X = 2) ∨
      (χ = 0 ∧ ((ms = [2,2,2,2] ∧ canonicalOrder E X = 2) ∨
        (List.Perm ms [2, 3, 6] ∧ canonicalOrder E X = 6) ∨
        (List.Perm ms [2, 4, 4] ∧ canonicalOrder E X = 4) ∨
        (ms = [3, 3, 3] ∧ canonicalOrder E X = 3))) := by
  have h : 0 ≤ 2 * (curveGenus B : ℤ) + χ := by omega
  have he : 2 * (curveGenus B : ℤ) + χ = χ := by omega
  constructor
  · intro hk
    have hz := ellipticDegree_eq_zero_of_kodairaDimension_zero hp e c hd hc hg hm hs hk
    have hl := commonDenominator_cases_of_ellipticDegree_zero hp hs h hz
    rwa [he,← canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz] at hl
  · intro hl
    apply (kodairaDimension_eq_zero_iff_multipleFiberList hp e c hd hc hg hm hs hb hχ).mpr
    tauto

end ComplexGeometry
