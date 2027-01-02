module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SuccessorDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Meromorphic.AdjointPower
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.AlgebraicDimension.Zero.NumericalTwist
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SuccessorTwist

/-!
# An obstruction in degree two to a nonempty pluricanonical divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsMinimalSurface

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hs : s ≠ 0) (hF : 0 ≤ F.intersectionNumber hm.dimension F)
  {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)

include hm ha hs hF hp hu

/-- Vanishing in degree two for one adjoint line forces effectivity
of the canonical line under the indicated numerical inequality. -/
theorem exists_canonical_section_of_adjoint_vanishing (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected hm.dimension)
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hle : finrank ℂ ((canonicalLine E X).cohomology 1) ≤
      finrank ℂ ((canonicalLine E X).cohomology 2))
    (hz : Subsingleton (((canonicalLine E X).tensor F).cohomology 2)) :
    ∃ t : (canonicalLine E X).sections, t ≠ 0 := by
  let B := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
  have he := hm.three_terms_successor ha hs hF hp hu
  have h₁ := hm.finrank_one_successor_pos ha hs hF hp hu D hc h₂ hz
  let h₀ : Subsingleton (B.cohomology 2) :=
    subsingleton_successor_of_effective_power hm.dimension hu hs hz hp
  have hb : finrank ℂ (B.cohomology 2) = 0 := finrank_zero_of_subsingleton
  have hn : 0 < finrank ℂ B.sections := by
    dsimp only [B] at hb ⊢
    omega
  let := B.finiteDimensional_sections
  let := finrank_pos_iff.mp hn
  obtain ⟨w,hw⟩ := exists_ne (0 : B.sections)
  apply exists_section_of_adjoint_successor ha hp hu hs
  exact hw

/-- If the first and zeroth canonical dimensions together do not
exceed the positive second dimension, then adding this part cannot
kill the second cohomology. -/
theorem finrank_two_adjoint_pos (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected hm.dimension)
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hle : finrank ℂ (canonicalLine E X).sections + finrank ℂ ((canonicalLine E X).cohomology 1) ≤
      finrank ℂ ((canonicalLine E X).cohomology 2)) :
    0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) := by
  have h := section_bound_of_twist hm.dimension ha hs hF
    (show F.picardClass * (canonicalLine E X).picardClass =
        ((canonicalLine E X).tensor F).picardClass by rw [picardClass_tensor,mul_comm])
  by_contra! hn
  let := ((canonicalLine E X).tensor F).finiteDimensional_cohomology 2
  have hz := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  obtain ⟨t,ht⟩ := hm.exists_canonical_section_of_adjoint_vanishing ha hs hF hp hu D hc h₂
    (by omega) hz
  let := (canonicalLine E X).finiteDimensional_sections
  have h₀ : 0 < finrank ℂ (canonicalLine E X).sections :=
    finrank_pos_iff.mpr (nontrivial_of_ne t 0 ht)
  omega

end ComplexGeometry.IsMinimalSurface
