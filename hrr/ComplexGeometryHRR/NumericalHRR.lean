module

public import ComplexGeometryHRR.SheafCharacteristicNumber
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault

public section

/-! Numerical HRR with a sheaf and its local rank as the only bundle data. -/

noncomputable section
open CategoryTheory Module
open scoped ContDiff Manifold
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
  {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)

/-- Integral of the top component of the Chern character of the bundle
represented by the locally free sheaf times the Todd class of the holomorphic tangent bundle. The
orientation uses real and imaginary parts in consecutive pairs. -/
@[expose] def chernCharacterToddNumber : ℚ :=
  IndexInterop.sheafCharacteristicNumber E X
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ)) N hf

/-- Every choice of complex coordinates gives this same characteristic number. -/
theorem chernCharacterToddNumber_eq_in_coordinates {n : ℕ}
    (e : E ≃L[ℂ] (Fin n → ℂ)) :
    chernCharacterToddNumber N hf = IndexInterop.sheafCharacteristicNumber E X e N hf :=
  IndexInterop.sheafCharacteristicNumber_independent E X _ N hf e hf

/-- Hirzebruch–Riemann–Roch for the sheaf of sections of a holomorphic
bundle of fixed finite rank on a compact Hausdorff complex manifold. -/
theorem hirzebruchRiemannRoch :
    (moduleEulerChar N : ℚ) = chernCharacterToddNumber N hf :=
  IndexInterop.euler_eq_sheafCharacteristicNumber E X
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ)) N hf

/-- Isomorphic locally framed sheaves have the same characteristic number, even when the
given frames have different ranks, on a compact Hausdorff finite-dimensional complex manifold. -/
theorem chernCharacterToddNumber_eq_of_iso
    {P : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {s : ℕ}
    (hp : HolomorphicModule.HasLocalFrames P s) (hi : Nonempty (N ≅ P)) :
    chernCharacterToddNumber N hf = chernCharacterToddNumber P hp := by
  obtain ⟨i⟩ := hi
  rw [← hirzebruchRiemannRoch, ← hirzebruchRiemannRoch, moduleEulerChar_eq_of_iso i]

/-- The same number with the full range of contributing cohomology groups explicit. -/
theorem hirzebruchRiemannRoch_sum :
    ((∑ q ∈ Finset.range (finrank ℂ E + 1),
      (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology N q) : ℤ) : ℚ) =
        chernCharacterToddNumber N hf := by
  rw [← hirzebruchRiemannRoch, moduleEulerChar_eq_sum (n := finrank ℂ E + 1)
    (fun _ hq ↦ ANNSComparison.subsingleton_cohomology E X N hf hq)]

end ComplexGeometry
