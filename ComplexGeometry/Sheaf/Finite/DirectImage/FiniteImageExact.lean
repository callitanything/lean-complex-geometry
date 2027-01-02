module

import ComplexGeometry.Sheaf.Finite.DirectImage.FiniteImage
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Topology.Sheaves.Functors

/-!
# Exact direct image for a finite map

The right adjoint already preserves limits. Use the result on local lifts
to get preservation of epimorphisms and hence of finite colimits.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X Y : TopCat.{0}} (p : X ⟶ Y)

/-- Exactness on abelian sheaves, including maps with branch points. -/
theorem preservesFiniteColimits_pushforward [T2Space X] (hc : IsClosedMap p)
    (hf : ∀ y, Set.Finite (p ⁻¹' {y})) :
    PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{0} p) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} p
  let : Functor.PreservesEpimorphisms P := ⟨fun f ↦ epi_pushforward_of_finite_fibers p hc hf f⟩
  let : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBinaryProducts P
  apply +allowSynthFailures Functor.preservesFiniteColimits_of_preservesHomology
  · exact Functor.preservesHomology_of_preservesEpis_and_kernels P
  · exact Functor.additive_of_preservesBinaryBiproducts P

end ComplexGeometry
