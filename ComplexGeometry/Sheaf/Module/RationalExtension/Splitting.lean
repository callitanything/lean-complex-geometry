module

import ComplexGeometry.Sheaf.Module.RationalExtension.Trivialization
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Module.RationalExtension.Exact

/-!
# A nonzero holomorphic class obstructs a splitting
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem projection_not_split (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (q : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ T.moduleSheaf E) :
    q ≫ T.projection E ≠ 𝟙 _ := by
  intro h
  let u : HolomorphicFunction E (⊤ : Opens X) := 1
  apply hn
  apply T.class_zero_of_lift_one (q.val.app (op ⊤) u)
  exact congrArg (fun f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶
    SheafOfModules.unit (holomorphicStructureSheaf E X) ↦ f.val.app (op ⊤) u) h

theorem inclusion_not_split (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (r : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    T.inclusion E ≫ r ≠ 𝟙 _ := by
  intro h
  have he := T.shortExact E
  let a := ShortComplex.Splitting.ofExactOfRetraction
    (T.shortComplex E) he.exact r h he.epi_g
  exact T.projection_not_split hn a.s a.s_g

end ComplexGeometry.RationalExtension
