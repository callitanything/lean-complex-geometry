module

public import ComplexGeometry.Surface.Divisor.Component.WeightedComponents
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Divisor.Weight.WeightedValues
import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Intersection with arbitrary effective combinations of the components
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

variable [Fintype ↥(divisorComponents s)]

/-- Every effective combination has compact support. -/
theorem weightedDivisor (m : ↥(divisorComponents s) → ℕ) :
    IsCompactDivisor (D.weighted m) :=
  D.of_subset (D.weighted_subset m)

theorem zero_iff_weightOn (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    a.val x = 0 ↔ ∃ i, 0 < D.weightOn i a ∧ x ∈ i.val := by
  rw [← not_iff_not]
  simp only [not_exists,not_and,← (D.equations.reduced _).eq_zero_iff]
  simpa [Nat.pos_iff_ne_zero] using (D.presents_of_subset h).ne_zero_iff x

theorem exists_zero_weighted_iff (m : ↥(divisorComponents s) → ℕ) :
    (∃ x, (D.weighted m).val x = 0) ↔ m ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩ rfl
    obtain ⟨j,hj,_⟩ := (D.weighted_zero_iff _).mp hx
    exact lt_irrefl 0 hj
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    obtain ⟨x,hx⟩ := j.property.1.1.nonempty
    exact ⟨x,(D.weighted_zero_iff m).mpr ⟨j,Nat.pos_of_ne_zero hj,hx⟩⟩

variable [T2Space X] (d : finrank ℂ E = 2)

theorem degree_weighted (m : ↥(divisorComponents s) → ℕ) (N : LineCocycle E X ν) :
    (D.weightedDivisor m).degree d N =
      ∑ j : ↥(divisorComponents s), (m j : ℤ) * (D.componentDivisor j).degree d N := by
  rw [D.degree_eq_sum_of_subset d (D.weighted_subset m)]
  simp only [D.weightOn_weighted,D.degree_component]

theorem degree_eq_weighted_of_subset (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})
    (N : LineCocycle E X ν) :
    (D.of_subset h).degree d N =
      (D.weightedDivisor fun j ↦ D.weightOn j a).degree d N := by
  simp only [D.degree_weighted,D.degree_eq_sum_of_subset d h,D.degree_component]

theorem degree_quotient (m : ↥(divisorComponents s) → ℕ)
    {f : (weightedTensor D.equations.line m).Hom L}
    (hf : f.mapSections (D.weighted m) = s) (N : LineCocycle E X ν) :
    (D.residual hf).degree d N = (D.weightedDivisor (D.weight - m)).degree d N := by
  rw [D.degree_eq_weighted_of_subset d
    (show {x | f.val x = 0} ⊆ {x | s.val x = 0} from fun _ hx ↦ zero_of_residual hf hx)]
  have he : (fun j ↦ D.weightOn j f) = D.weight - m := by
    funext j
    have hv : D.weight j = D.weightOn j (D.weighted m) + D.weightOn j f :=
      D.weight_eq_add_of_factor j hf
    rw [D.weightOn_weighted] at hv
    simp [Pi.sub_apply,hv]
  rw [he]

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
