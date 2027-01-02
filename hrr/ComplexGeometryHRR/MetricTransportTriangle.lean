module

public import ComplexGeometryHRR.MetricTransportComposition
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.CompactSupportFunctoriality

@[expose] public section

/-! Cancellation of the middle homeomorphism in compactly supported K theory. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
variable {A B C : Type} [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
  [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
  [TopologicalSpace C] [LocallyCompactSpace C] [T2Space C]

theorem supported_transport_triangle (F : A ≃ₜ B) (G : A ≃ₜ C)
    (c : CompactSupportKZero C) :
    compactSupportKZeroHomeomorph G.symm c =
      compactSupportKZeroHomeomorph F.symm
        (compactSupportKZeroHomeomorph (F.symm.trans G).symm c) := by
  rw [supported_homeomorph_trans]
  have h : (F.symm.trans G).symm.trans F.symm = G.symm := by
    ext x
    simp
  rw [h]

end IndexInterop
