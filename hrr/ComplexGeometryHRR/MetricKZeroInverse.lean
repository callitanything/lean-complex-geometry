module

public import ComplexGeometryHRR.MetricTangentClass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.CompactSupportFunctoriality

@[expose] public section

/-! The inverse of the supported K-theory equivalence is the transport by
the inverse homeomorphism. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
variable {A B : Type} [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
  [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]

theorem supported_homeomorph_equiv_symm (F : A ≃ₜ B) (c : CompactSupportKZero B) :
    (compactSupportKZeroHomeomorphEquiv F).symm c = compactSupportKZeroHomeomorph F.symm c := by
  apply (compactSupportKZeroHomeomorphEquiv F).injective
  rw [AddEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (compactSupportKZeroHomeomorph_symm F.symm) c).symm

end IndexInterop
