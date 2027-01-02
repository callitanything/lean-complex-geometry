module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor

/-!
# Denominators and degree of the multiple fiber correction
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

theorem multipleFiberCorrection_den (b : B) :
    (multipleFiberCorrection hp hs b).den = fiberMultiplicity hp hs b := by
  rw [multipleFiberCorrection_apply,show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp,
    Rat.natCast_sub_den,Rat.inv_natCast_den_of_pos (fiberMultiplicity_pos hp hs b)]

theorem multipleFiberCorrection_support :
    support (multipleFiberCorrection hp hs) = multipleFiberValues hp hs := by
  ext b
  constructor
  · intro hb
    by_contra hn
    have hh := le_antisymm (show fiberMultiplicity hp hs b ≤ 1 from not_lt.mp hn)
      (fiberMultiplicity_pos hp hs b)
    exact hb (by simp [multipleFiberCorrection_apply,hh])
  · intro hb
    exact ((multipleFiberCorrection_pos_iff hp hs b).mpr hb).ne'

variable [CompactSpace B]

theorem multipleFiberCorrection_toFinset :
    (multipleFiberCorrection hp hs).finite_support.toFinset =
      (finite_multipleFiberValues hp hs).toFinset :=
  Finset.ext fun b ↦ by simp only [Finite.mem_toFinset,multipleFiberCorrection_support]

theorem commonDenominator_multipleFiberCorrection_dvd_iff (k : ℕ) :
    commonDenominator (multipleFiberCorrection hp hs) ∣ k ↔
      ∀ b : B, fiberMultiplicity hp hs b ∣ k := by
  simp only [commonDenominator_dvd_iff,multipleFiberCorrection_den]

theorem commonDenominator_multipleFiberCorrection :
    commonDenominator (multipleFiberCorrection hp hs) =
      (finite_multipleFiberValues hp hs).toFinset.lcm (fiberMultiplicity hp hs) := by
  rw [commonDenominator,multipleFiberCorrection_toFinset]
  simp only [multipleFiberCorrection_den]

theorem rationalDegree_multipleFiberCorrection (d : ℤ) :
    rationalDegree (multipleFiberCorrection hp hs) d =
      (d : ℚ) + ∑ b ∈ (finite_multipleFiberValues hp hs).toFinset,
        (1 - (fiberMultiplicity hp hs b : ℚ)⁻¹) := by
  rw [rationalDegree,multipleFiberCorrection_toFinset]
  rfl

end ComplexGeometry
