module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
public import ComplexGeometry.AnalyticSet.Regular.RegularCriterion

/-!
# The primitive weight and differential on an irreducible support
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections} (D : IsCompactDivisor s)
  [Fintype ↥(divisorComponents s)]

theorem primitiveWeight_eq_one_of_irreducible
    (h : IsIrreducibleAnalyticSubset E {x | s.val x = 0}) (i : ↥(divisorComponents s)) :
    D.primitiveWeight i = 1 := by
  classical
  have he (k : ↥(divisorComponents s)) : k.val = {x | s.val x = 0} :=
    Set.Subset.antisymm k.property.1.2 (k.property.2 ⟨h,Subset.refl _⟩ k.property.1.2)
  have hs : Finset.univ = ({i} : Finset ↥(divisorComponents s)) := by
    ext k
    simp [show k = i from Subtype.ext ((he k).trans (he i).symm)]
  have hg := D.gcd_primitiveWeight h.nonempty
  simpa [hs] using hg

theorem transverse_primitive_of_regular (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (h : IsIrreducibleAnalyticSubset E {x | s.val x = 0}) {x : X}
    (hx : x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}) :
    Surjective (sectionDifferential D.primitiveSection x) := by
  obtain ⟨i,hi⟩ := D.exists_component hx.1
  obtain ⟨c,rfl,hc⟩ := mem_regularLocus_iff_exists_transverseArc.mp hx
  obtain ⟨ho,hn⟩ := (D.equations.transverse_iff i hc.1).mpr ⟨hi,hc⟩
  have ht : D.primitiveLine.orderAlong D.primitiveSection c = 1 := by
    have hw := presents_weightedSection D.equations.line D.equations.sectionAt D.primitiveWeight
    rw [hw.orderAlong hc.1 ho hn,D.primitiveWeight_eq_one_of_irreducible h i,Nat.cast_one]
  have hz := (D.primitive_zero_iff (c 0)).mpr hx.1
  apply (multiplicityAt_eq_one_iff e hz).mp
  exact le_antisymm ((multiplicityAt_le_orderAlong D.primitiveSection hc.1).trans_eq ht)
    (Order.one_le_iff_pos.mpr ((D.primitiveLine.multiplicityAt_pos _ _).mpr hz))

end ComplexGeometry.LineCocycle.IsCompactDivisor
