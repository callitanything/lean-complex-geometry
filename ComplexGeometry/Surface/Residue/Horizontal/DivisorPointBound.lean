module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorVanishing
import ComplexGeometry.Curve.Degree.DistinctZerosDegree
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A point count sufficient for first cohomology vanishing on a compact divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u v

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

include D d in
/-- It suffices for a section to meet each component in sufficiently
many distinct points and to have finite intersection with the divisor. -/
theorem exists_point_bound_cohomology_one :
    ∃ n : ℕ, 0 < n ∧ ∀ {κ : Type v} {K : LineCocycle E X κ} (t : K.sections),
      (commonZeros s t).Finite →
      (∀ j : ↥(divisorComponents s), ∃ x : Fin n → X, Injective x ∧
        ∀ r, x r ∈ j.val ∧ t.val (x r) = 0) →
      Subsingleton (moduleCohomology (divisorModule s K) 1) := by
  obtain ⟨a,ha⟩ := exists_bound_cohomology_one.{u,v} D d
  refine ⟨a.toNat + 1, Nat.succ_pos _, ?_⟩
  intro κ K t hf ht
  apply ha K
  intro j
  obtain ⟨x,hx,hz⟩ := ht j
  have he : (j.val ∩ {x | t.val x = 0}).Finite :=
    hf.subset fun _ h ↦ ⟨component_zero j h.1,h.2⟩
  exact lt_of_lt_of_le (by omega)
    ((D.normalization j d).isNormalization.card_le_degreeOnCurve he hx hz)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
