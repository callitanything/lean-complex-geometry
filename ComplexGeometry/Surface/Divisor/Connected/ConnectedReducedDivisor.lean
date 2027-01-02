module

public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection

/-!
# Numerical connectedness of a connected reduced compact curve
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
  [T2Space X] (d : finrank ℂ E = 2)

include D d in
theorem finite_commonZeros_of_weight_one (he : b.mapSections a = s)
    (hw : ∀ i, D.weight i = 1) : (commonZeros b a).Finite := by
  apply ((D.residual he).finite_commonZeros_iff d).mpr
  intro j
  by_contra! hn
  exact D.weight_one_excludes_common (D.residualComponent he j) he (hw _) hn
    (fun _ hx ↦ component_zero j hx)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem commonZeros_nonempty_of_connected (he : b.mapSections a = s)
    (hc : IsConnected {x | s.val x = 0})
    (ha : ∃ x, a.val x = 0) (hb : ∃ x, b.val x = 0) : (commonZeros b a).Nonempty := by
  have hu : {x | s.val x = 0} ⊆ {x | b.val x = 0} ∪ {x | a.val x = 0} := by
    intro x hx
    change s.val x = 0 at hx
    rw [← he,Hom.mapSections_apply,mul_eq_zero] at hx
    exact hx
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,_,hz⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
    (show IsClosed {x | b.val x = 0} from isClosed_equal b 0)
    (show IsClosed {x | a.val x = 0} from isClosed_equal a 0) hu
    ⟨y,zero_of_residual he hy,hy⟩ ⟨x,zero_of_dividesSection ⟨b,he⟩ hx,hx⟩
  exact ⟨z,hz⟩

theorem isNumericallyConnected_of_weight_one (hc : IsConnected {x | s.val x = 0})
    (hw : ∀ i, D.weight i = 1) : D.IsNumericallyConnected d := by
  refine ⟨hc.nonempty,?_⟩
  intro μ J t f he ht hf
  exact ((D.residual he).degree_pos_iff d (D.finite_commonZeros_of_weight_one d he hw)).mpr
    (commonZeros_nonempty_of_connected he hc ht hf)

theorem isNumericallyConnected_of_reduced (hr : L.IsReducedSection s S)
    (hc : IsConnected S) : D.IsNumericallyConnected d :=
  D.isNumericallyConnected_of_weight_one d (by rwa [show {x | s.val x = 0} = S from
    Set.ext hr.eq_zero_iff]) (fun j ↦ D.weight_of_reduced j hr)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
