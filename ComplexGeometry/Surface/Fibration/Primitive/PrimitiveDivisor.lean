module

public import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveWeights
public import ComplexGeometry.Surface.Divisor.Component.WeightedComponents
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
import ComplexGeometry.Divisor.Weight.WeightedPower
import ComplexGeometry.Surface.Divisor.Component.WeightedDegree

/-!
# The primitive effective divisor and the multiplicity of a compact divisor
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

/-- The greatest common divisor of the multiplicities, zero for the empty divisor. -/
def multiplicity : ℕ := Finset.univ.gcd D.weight

/-- The multiplicities after removal of their common divisor. -/
abbrev primitiveWeight := IntersectionMatrix.primitive D.weight

theorem multiplicity_mul_primitiveWeight : D.multiplicity * D.primitiveWeight C = D.weight C :=
  IntersectionMatrix.gcd_mul_primitive _ _

theorem primitiveWeight_pos : 0 < D.primitiveWeight C :=
  IntersectionMatrix.primitive_pos D.weight_pos _

theorem multiplicity_pos (hx : ∃ x, s.val x = 0) : 0 < D.multiplicity := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨j,_⟩ := D.exists_component hx
  have : Nonempty ↥(divisorComponents s) := ⟨j⟩
  exact IntersectionMatrix.gcd_pos D.weight_pos

theorem gcd_primitiveWeight (hx : ∃ x, s.val x = 0) :
    Finset.univ.gcd D.primitiveWeight = 1 := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨j,_⟩ := D.exists_component hx
  have : Nonempty ↥(divisorComponents s) := ⟨j⟩
  exact IntersectionMatrix.gcd_primitive D.weight_pos

abbrev primitiveLine := weightedTensor D.equations.line D.primitiveWeight

abbrev primitiveSection : D.primitiveLine.sections := D.weighted D.primitiveWeight

theorem primitiveDivisor : IsCompactDivisor D.primitiveSection :=
  D.weightedDivisor _

theorem primitive_zero_iff (x : X) : D.primitiveSection.val x = 0 ↔ s.val x = 0 := by
  rw [primitiveSection,D.weighted_zero_iff]
  refine ⟨fun ⟨i,_,h⟩ ↦ component_zero i h,fun h ↦ ?_⟩
  obtain ⟨i,hi⟩ := D.exists_component h
  exact ⟨i,D.primitiveWeight_pos i,hi⟩

theorem presents_primitive_pow (n : ℕ) :
    Presents D.equations.line D.equations.sectionAt (fun i ↦ n * D.primitiveWeight i)
      (D.primitiveLine.powSection D.primitiveSection n) :=
  (presents_weightedSection _ _ _).pow _

theorem exists_iso_primitive_pow_of_weights (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})
    (n : ℕ) (he : ∀ i, D.weightOn i a = n * D.primitiveWeight i) :
    ∃ e : K.Iso (D.primitiveLine.power n),
      e.sectionsEquiv a = D.primitiveLine.powSection D.primitiveSection n := by
  have hp := D.presents_of_subset h
  rw [funext he] at hp
  have hq := D.presents_primitive_pow n
  exact (hp.dividesSection hq le_rfl).exists_iso (hq.dividesSection hp le_rfl)
    (D.of_subset h).dense

theorem exists_iso_primitive_pow :
    ∃ e : L.Iso (D.primitiveLine.power D.multiplicity),
      e.sectionsEquiv s = D.primitiveLine.powSection D.primitiveSection D.multiplicity :=
  D.exists_iso_primitive_pow_of_weights (Subset.refl _) _
    (fun j ↦ (D.multiplicity_mul_primitiveWeight j).symm)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
