module

import ComplexGeometry.Surface.Blowup.Lift.ParametrizedLift
import ComplexGeometry.Surface.Normalization.IrreducibleGenus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.AnalyticSet.Component.IrreducibleImage
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Irreducibility of the strict transform by lifting the normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  (e : E ≃L[ℂ] ℂ × ℂ) (a : M)

theorem irreducible_strictTransformSet
    (hr : H.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0}) :
    IsIrreducibleAnalyticSubset E (strictTransformSet e a {x | s.val x = 0}) := by
  obtain ⟨B,_,_,_,_,_,_,f,hf⟩ := hr.exists_connected_normalization (finrank_eq_two e) hi
  have hn : ∃ y, f y ≠ a := by
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    by_cases hb : f b = a
    · have : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
      exact hb ▸ (hf.eventually_ne b).exists
    exact ⟨b,hb⟩
  rw [← hf.range_eq,← range_curveLift e a hf.holomorphic hn]
  have hh := contMDiff_curveLift e a hf.holomorphic hn
  exact isIrreducibleAnalyticSubset_range hh hh.continuous.isProperMap

end ComplexGeometry.PointBlowup
