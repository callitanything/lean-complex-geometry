module

import ComplexGeometry.Surface.Divisor.Connected.WeightedConnectedness
public import ComplexGeometry.Surface.Divisor.Connected.ConnectedCurveGraph
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Divisor.Connected.ConnectedReducedDivisor
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection

/-!
# Connectedness of the support and of the intersection graph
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
theorem connected_graph_iff :
    (curveIntersectionGraph E {x | s.val x = 0}).Connected ↔ IsConnected {x | s.val x = 0} := by
  let : Finite ↥(divisorComponents s) := D.finite.to_subtype
  constructor
  · intro hc
    have he := isConnected_iUnion_of_graph (fun C : ↥(divisorComponents s) ↦ C.val)
      hc D.hypersurface.connected_component
    rwa [D.hypersurface.iUnion_components] at he
  intro hc
  exact connected_intersectionGraph (fun C : ↥(divisorComponents s) ↦ C.val)
    (fun C ↦ C.property.1.1.analytic.isClosed) (fun C ↦ C.property.1.1.nonempty)
    (D.hypersurface.iUnion_components.symm ▸ hc)

variable [T2Space X] (d : finrank ℂ E = 2)

theorem IsNumericallyConnected.isConnected (h : D.IsNumericallyConnected d) :
    IsConnected {x | s.val x = 0} := by
  classical
  let := D.finite.fintype
  refine ⟨h.1,isPreconnected_closed_iff.mpr ?_⟩
  intro U V hU hV hsub h₁ h₂
  by_contra hnone
  have split (i : ↥(divisorComponents s)) : i.val ⊆ U ∨ i.val ⊆ V := by
    by_contra! hne
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hne.1
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hne.2
    have hi := D.hypersurface.connected_component i
    obtain ⟨z,hz,hz'⟩ := isPreconnected_closed_iff.mp hi.isPreconnected U V hU hV
      (i.property.1.2.trans hsub)
      ⟨y,hy,(hsub (component_zero i hy)).resolve_right hy'⟩
      ⟨x,hx,(hsub (component_zero i hx)).resolve_left hx'⟩
    exact hnone ⟨z,component_zero i hz,hz'⟩
  let u := fun i : ↥(divisorComponents s) ↦ if i.val ⊆ U then D.weight i else 0
  let v := fun i : ↥(divisorComponents s) ↦ if i.val ⊆ U then 0 else D.weight i
  have hu : u ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := h₁
    obtain ⟨i,hi⟩ := D.exists_component hx
    have hi' : i.val ⊆ U :=
      (split i).resolve_right fun hh ↦ hnone ⟨x,hx,hx',hh hi⟩
    exact Function.ne_iff.mpr ⟨i,by simpa [u,hi'] using (D.weight_pos i).ne'⟩
  have hv : v ≠ 0 := by
    obtain ⟨y,hy,hy'⟩ := h₂
    obtain ⟨i,hi⟩ := D.exists_component hy
    have hi' : ¬ i.val ⊆ U := fun hh ↦ hnone ⟨y,hy,hh hi,hy'⟩
    exact Function.ne_iff.mpr ⟨i,by simpa [v,hi'] using (D.weight_pos i).ne'⟩
  have he : u + v = D.weight := by
    funext i
    by_cases he : i.val ⊆ U <;> simp [u,v,he]
  have hc : commonZeros (D.weighted v) (D.weighted u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨i,hi,hiz⟩ := (D.weighted_zero_iff v).mp hz.1
    obtain ⟨j,hj,hjz⟩ := (D.weighted_zero_iff u).mp hz.2
    have hi' : ¬ i.val ⊆ U := fun hh ↦ by simp [v,hh] at hi
    have hj' : j.val ⊆ U := by by_contra hn; simp [u,hn] at hj
    exact hnone ⟨z,component_zero i hiz,hj' hjz,((split i).resolve_left hi') hiz⟩
  have hn := ((D.isMConnected_iff_weighted d 1).mp h).2 u v he hu hv
  rw [((D.weightedDivisor v).degree_eq_zero_iff d (hc ▸ finite_empty)).mpr hc] at hn
  exact zero_lt_one.not_ge hn

theorem isNumericallyConnected_iff_of_reduced (hr : L.IsReducedSection s S) :
    D.IsNumericallyConnected d ↔ IsConnected S := by
  refine ⟨fun h ↦ ?_,D.isNumericallyConnected_of_reduced d hr⟩
  rw [← show {x | s.val x = 0} = S from Set.ext hr.eq_zero_iff]
  exact h.isConnected D d

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
