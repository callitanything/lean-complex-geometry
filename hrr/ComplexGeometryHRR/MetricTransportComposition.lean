module

public import ComplexGeometryHRR.MetricSupportedClass
public import ComplexGeometryHRR.IntegratedThom
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.CompactSupportFunctoriality

@[expose] public section

/-! The transport of supported classes respects a composition of the
actual homeomorphisms. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle

variable {X Y Z : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

theorem supported_homeomorph_trans (e : X ≃ₜ Y) (f : Y ≃ₜ Z)
    (c : CompactSupportKZero X) :
    compactSupportKZeroHomeomorph f (compactSupportKZeroHomeomorph e c) =
      compactSupportKZeroHomeomorph (e.trans f) c := by
  unfold compactSupportKZeroHomeomorph
  rw [← AddMonoidHom.comp_apply, ← compactSupportKZeroPullback_comp]
  rfl

end IndexInterop
