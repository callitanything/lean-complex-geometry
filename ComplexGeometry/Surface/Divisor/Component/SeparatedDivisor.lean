module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
import ComplexGeometry.Divisor.Weight.WeightedPower
import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
import ComplexGeometry.Surface.Divisor.Component.WeightedDegree
import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph

/-!
# Factoring a compact divisor across two disjoint closed sets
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

include D in
theorem exists_factor_of_separation (hS : IsClosed S) (hT : IsClosed T)
    (hd : Disjoint S T) (h : {x | s.val x = 0} ⊆ S ∪ T) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections) (f : J.Hom L),
      f.mapSections t = s ∧ {x | t.val x = 0} ⊆ S ∧ {x | f.val x = 0} ⊆ T := by
  classical
  let := D.finite.fintype
  have cut (i : ↥(divisorComponents s)) : i.val ⊆ S ∨ i.val ⊆ T := by
    by_contra! hn
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hn.1
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hn.2
    have hi := D.hypersurface.connected_component i
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hi.isPreconnected S T hS hT
      (i.property.1.2.trans h)
      ⟨y,hy,(h (component_zero i hy)).resolve_right hy'⟩
      ⟨x,hx,(h (component_zero i hx)).resolve_left hx'⟩
    exact Set.disjoint_left.mp hd hz hz'
  let u := fun i : ↥(divisorComponents s) ↦ if i.val ⊆ S then D.weight i else 0
  have hle : u ≤ D.weight := fun i ↦ by by_cases hi : i.val ⊆ S <;> simp [u,hi]
  have hp := presents_weightedSection D.equations.line D.equations.sectionAt u
  obtain ⟨f,hf⟩ := hp.dividesSection D.presents hle
  refine ⟨_,_,D.weighted u,f,hf,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hix⟩ := (D.weighted_zero_iff u).mp hx
    have hi' : i.val ⊆ S := by by_contra hn; simp [u,hn] at hi
    exact hi' hix
  · intro x hx
    have hsub : {x | f.val x = 0} ⊆ {x | s.val x = 0} := fun _ hy ↦ zero_of_residual hf hy
    obtain ⟨i,hi,hix⟩ := (D.zero_iff_weightOn hsub).mp hx
    have hi' : ¬ i.val ⊆ S := by
      intro hn
      have he : D.weight i = D.weightOn i (D.weighted u) + D.weightOn i f :=
        D.weight_eq_add_of_factor i hf
      rw [D.weightOn_weighted,show u i = D.weight i by simp [u,hn]] at he
      omega
    exact ((cut i).resolve_left hi') hix

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
