module

public import ComplexGeometry.Surface.Divisor.Component.WeightedDegree
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
import ComplexGeometry.Divisor.Weight.WeightedPower
import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations

/-!
# A finite multiplicity test for numerical connectedness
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

theorem ne_zero_weightOn_iff (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    (fun j ↦ D.weightOn j a) ≠ 0 ↔ ∃ x, a.val x = 0 := by
  rw [← D.exists_zero_weighted_iff]
  exact exists_congr fun _ ↦ (D.weighted_zero_iff _).trans (D.zero_iff_weightOn h).symm

variable [T2Space X] (d : finrank ℂ E = 2)

theorem isMConnected_iff_weighted (n : ℤ) :
    D.IsMConnected d n ↔ (∃ x, s.val x = 0) ∧
      ∀ u v : ↥(divisorComponents s) → ℕ, u + v = D.weight → u ≠ 0 → v ≠ 0 →
      n ≤ (D.weightedDivisor v).degree d (weightedTensor D.equations.line u) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro u v huv hu hv
    have hle : u ≤ D.weight := huv ▸ le_self_add
    obtain ⟨f,hf⟩ :=
      (presents_weightedSection D.equations.line D.equations.sectionAt u).dividesSection
        D.presents hle
    have he : D.weight - u = v := by
      rw [← huv]
      funext i
      simp
    have hz : ∃ x, f.val x = 0 := by
      apply (D.ne_zero_weightOn_iff (show {x | f.val x = 0} ⊆ {x | s.val x = 0} from
        fun _ hx ↦ zero_of_residual hf hx)).mp
      intro hn
      apply hv
      funext i
      have hw : D.weight i = D.weightOn i (D.weighted u) + D.weightOn i f :=
        D.weight_eq_add_of_factor i hf
      rw [D.weightOn_weighted] at hw
      have hi : D.weightOn i f = 0 := congrFun hn i
      have hval : u i + v i = D.weight i := congrFun huv i
      exact Nat.add_left_cancel (hval.trans (by rw [hw,hi]; rfl))
    rw [← he,← D.degree_quotient d u hf]
    exact h.2 _ _ hf ((D.exists_zero_weighted_iff _).mpr hu) hz
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro μ J t f he ht hf
    have h₁ : {x | t.val x = 0} ⊆ {x | s.val x = 0} :=
      fun _ hh ↦ zero_of_dividesSection ⟨f,he⟩ hh
    have h₂ : {x | f.val x = 0} ⊆ {x | s.val x = 0} := fun _ hh ↦ zero_of_residual he hh
    obtain ⟨e,_⟩ := D.presents_of_subset h₁
    rw [D.degree_eq_weighted_of_subset d h₂,← degree_eq_of_iso _ d e]
    exact h _ _ (funext fun i ↦ (D.weight_eq_add_of_factor i he).symm)
      ((D.ne_zero_weightOn_iff h₁).mpr ht) ((D.ne_zero_weightOn_iff h₂).mpr hf)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
