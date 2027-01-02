module

import ComplexGeometry.Surface.Ruled.Numerical.CharacteristicNumbers
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.MinimalModel.Square

/-!
# The ruled row on a minimal model and its blowups
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

theorem numbers_of_ruled_model {g : ℕ} (h : IsRuledSurface E M.Space g) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 - (g : ℤ) ∧
      (bettiNumber X 2).toNat = 2 + M.steps ∧
      canonicalSquare X M.finrank = 8 * (1 - (g : ℤ)) - (M.steps : ℤ) ∧
      eulerChar X = 4 * (1 - (g : ℤ)) + M.steps := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  obtain ⟨ht,hk,he⟩ := h.characteristic_numbers
  refine ⟨M.structureEulerChar_eq.trans ht,?_,?_,?_⟩
  · rw [M.steps_eq,h.secondBettiNumber_eq_two]
    norm_num
  · rw [M.canonicalSquare_eq] at hk
    omega
  · rw [← topologicalEulerChar_eq_eulerChar X, M.eulerChar_eq,
      topologicalEulerChar_eq_eulerChar M.Space,he]

theorem numbers_of_ruled_class (h : M.HasClass .ruled) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    ∃ g : ℕ, 0 < g ∧ firstBettiNumber X = ((2 * g : ℕ) : ℕ∞) ∧
      bettiNumber M.Space 2 = 2 ∧ canonicalSquare M.Space M.finrank = 8 * (1 - (g : ℤ)) ∧
      eulerChar M.Space = 4 * (1 - (g : ℤ)) ∧
      eulerChar X = 4 * (1 - (g : ℤ)) + M.steps := by
  obtain ⟨g,hg,hr⟩ := (show ∃ g : ℕ, 0 < g ∧ IsRuledSurface E M.Space g from h)
  exact ⟨g,hg,M.firstBettiNumber_eq.trans hr.firstBettiNumber_eq,hr.secondBettiNumber_eq_two,
    hr.characteristic_numbers.2.1,hr.characteristic_numbers.2.2,(M.numbers_of_ruled_model hr).2.2.2⟩

theorem canonicalSquare_add_eulerChar_of_ruled_class (h : M.HasClass .ruled) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨g,_,hr⟩ := (show ∃ g : ℕ, 0 < g ∧ IsRuledSurface E M.Space g from h)
  obtain ⟨he,_,hk,ht⟩ := M.numbers_of_ruled_model hr
  change canonicalSquare X M.finrank + eulerChar X = _
  omega

end ComplexGeometry.MinimalModel
