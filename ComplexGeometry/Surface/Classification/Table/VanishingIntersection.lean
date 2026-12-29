module

public import ComplexGeometry.Surface.Intersection.Pairing.Projection
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Ruled.Rational.FibreNumbers
public import ComplexGeometry.Surface.Classification.Table.Negative

/-!
# A rational first Chern obstruction to a ruling
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Torsion information at the level of cohomology suffices here. -/
theorem LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
    {ι κ : Type*} (L : LineCocycle E X ι) (hL : L.rationalFirstChern = 0)
    (d : finrank ℂ E = 2) (K : LineCocycle E X κ) : L.intersectionNumber d K = 0 := by
  rw [intersectionNumber_eq_eval_firstChern,(rationalize_eq_zero_iff L.firstChern).mp hL]
  rfl

theorem IsRuledSurface.canonical_rationalFirstChern_ne_zero {g : ℕ}
    (h : IsRuledSurface E X g) : (canonicalLine E X).rationalFirstChern ≠ 0 := by
  obtain ⟨hX,B,_,_,_,_,_,_,_,p,_,hp⟩ := h
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  intro hz
  have hk := (hp.sphere_fibre_numbers hX.dimension b).2.2.2
  rw [LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero _ hz] at hk
  norm_num at hk

end ComplexGeometry
