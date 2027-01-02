module

import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Curve.Germ.ProductOrders
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Removing a divisor lowers the multiplicity at every point on its support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem zeroSet_mapSections (u : K.Hom L) (t : K.sections) :
    {x | (u.mapSections t).val x = 0} = {x | u.val x = 0} ∪ {x | t.val x = 0} := by
  ext x
  exact mul_eq_zero

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem dense_nonzero_of_mapSections {u : K.Hom L} {t : K.sections}
    (hd : Dense {x | (u.mapSections t).val x ≠ 0}) :
    Dense {x | u.val x ≠ 0} := by
  apply hd.mono
  intro x hx he
  exact hx (show u.val x * t.val x = 0 by rw [he,zero_mul])

theorem multiplicityAt_lt_of_mapSections {u : K.Hom L} {t : K.sections} {a : X}
    (hd : Dense {x | (u.mapSections t).val x ≠ 0}) (ha : t.val a = 0) :
    ((K.homLine L).multiplicityAt u a).toNat < (L.multiplicityAt (u.mapSections t) a).toNat := by
  have hu := multiplicityAt_ne_top_of_dense (dense_nonzero_of_mapSections hd) a
  have ht := (K.multiplicityAt_pos t a).mpr ha
  have hl := ENat.add_lt_add_of_le_of_lt hu le_rfl ht
  rw [add_zero] at hl
  rw [← ENat.natCast_lt_natCast,ENat.natCast_toNat hu,ENat.natCast_toNat (multiplicityAt_ne_top_of_dense hd a)]
  exact hl.trans_le (multiplicityAt_mapSections_ge u t a)

end LineCocycle

end ComplexGeometry
