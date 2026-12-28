module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFibreCorrection
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree

/-!
# Denominators and degree of the multiple fibre correction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

theorem multipleFibreCorrection_den (b : B) :
    (multipleFibreCorrection hp hs b).den = fibreMultiplicity hp hs b := by
  rw [multipleFibreCorrection_apply,show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp,
    Rat.natCast_sub_den,Rat.inv_natCast_den_of_pos (fibreMultiplicity_pos hp hs b)]

theorem multipleFibreCorrection_support :
    support (multipleFibreCorrection hp hs) = multipleFibreValues hp hs := by
  ext b
  constructor
  · intro hb
    by_contra hn
    have hh := le_antisymm (show fibreMultiplicity hp hs b ≤ 1 from not_lt.mp hn)
      (fibreMultiplicity_pos hp hs b)
    exact hb (by simp [multipleFibreCorrection_apply,hh])
  · intro hb
    exact ((multipleFibreCorrection_pos_iff hp hs b).mpr hb).ne'

variable [CompactSpace B]

theorem multipleFibreCorrection_toFinset :
    (multipleFibreCorrection hp hs).finite_support.toFinset =
      (finite_multipleFibreValues hp hs).toFinset :=
  Finset.ext fun b ↦ by simp only [Finite.mem_toFinset,multipleFibreCorrection_support]

theorem commonDenominator_multipleFibreCorrection_dvd_iff (k : ℕ) :
    commonDenominator (multipleFibreCorrection hp hs) ∣ k ↔
      ∀ b : B, fibreMultiplicity hp hs b ∣ k := by
  simp only [commonDenominator_dvd_iff,multipleFibreCorrection_den]

theorem commonDenominator_multipleFibreCorrection :
    commonDenominator (multipleFibreCorrection hp hs) =
      (finite_multipleFibreValues hp hs).toFinset.lcm (fibreMultiplicity hp hs) := by
  rw [commonDenominator,multipleFibreCorrection_toFinset]
  simp only [multipleFibreCorrection_den]

theorem rationalDegree_multipleFibreCorrection (d : ℤ) :
    rationalDegree (multipleFibreCorrection hp hs) d =
      (d : ℚ) + ∑ b ∈ (finite_multipleFibreValues hp hs).toFinset,
        (1 - (fibreMultiplicity hp hs b : ℚ)⁻¹) := by
  rw [rationalDegree,multipleFibreCorrection_toFinset]
  rfl

end ComplexGeometry
