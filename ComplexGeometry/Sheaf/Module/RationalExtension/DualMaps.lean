module

import ComplexGeometry.Sheaf.Module.RationalExtension.Splitting
import ComplexGeometry.Sheaf.Module.RationalExtension.UnitEnd
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Module.RationalExtension.Exact

/-!
# Every functional of a nonsplit extension factors through its quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [ConnectedSpace X]

theorem inclusion_comp_zero (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (f : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    T.inclusion E ≫ f = 0 := by
  obtain ⟨c,hc⟩ := exists_eq_scalarEnd_unit (T.inclusion E ≫ f)
  by_cases h : c = 0
  · rw [hc,h]
    exact add_left_cancel
      (((scalarEnd_add _ 0 0).symm.trans (by rw [add_zero])).trans (add_zero _).symm)
  · exfalso
    apply T.inclusion_not_split hn (f ≫ scalarEnd _ c⁻¹)
    rw [← Category.assoc, hc, ← scalarEnd_mul, inv_mul_cancel₀ h, scalarEnd_one]

/-- The scalar endomorphism acts on the target of the fixed projection. -/
theorem exists_scalar_factorization (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (f : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = T.projection E ≫ scalarEnd _ c := by
  have hs := T.shortExact E
  let : Epi (T.shortComplex E).g := hs.epi_g
  have hz : (T.shortComplex E).f ≫ f = 0 := T.inclusion_comp_zero hn f
  let g : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶
      SheafOfModules.unit (holomorphicStructureSheaf E X) := hs.exact.desc f hz
  have h : T.projection E ≫ g = f := hs.exact.g_desc f hz
  obtain ⟨c,hc⟩ := exists_eq_scalarEnd_unit g
  exact ⟨c,by rw [← hc,h]⟩

end ComplexGeometry.RationalExtension
