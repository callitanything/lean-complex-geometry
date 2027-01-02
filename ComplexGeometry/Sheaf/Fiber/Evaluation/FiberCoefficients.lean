module

import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberValueDivision
import ComplexGeometry.Sheaf.Module.Local.MinimalCoefficients
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Sheaf.Fiber.Evaluation.LocalFiberValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Fiber values detect the coefficients of a local frame

The target uses the divisor of the fiber, with multiplicities. No
smoothness condition is imposed on the fiber.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  (hn : ∃ x, p x ≠ b)
  [T2Space M] (hpr : IsProperMap p)
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

include hn hpr in
theorem coeff_zero_of_localFiberValue
    (hs : HolomorphicModule.IsFreeTuple s) (f : I → HolomorphicFunction ℂ D)
    (he : localFiberValue hp b hb (∑ i, f i • s i) = 0) :
    ∀ i, f i ⟨b, hb⟩ = 0 := by
  classical
  let W : Opens B := D ⊓ (CurveDivisor.line (CurveDivisor.point b)).domain b
  have hw : b ∈ W := ⟨hb, CurveDivisor.mem_domain (CurveDivisor.point b) b⟩
  have hz : localFiberValue hp b hw
      (HolomorphicModule.restrict _ inf_le_left (∑ i, f i • s i)) = 0 := by
    rw [localFiberValue_res]
    exact he
  obtain ⟨V, j, hv, t, ht⟩ := exists_division_of_localFiberValue_eq_zero hp b hw
    (show W ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b from inf_le_right)
    hn hpr _ hz
  have hcomp (q : HolomorphicFunction ℂ D) :
      holomorphicRestrict j (holomorphicRestrict inf_le_left q) =
        holomorphicRestrict (j.trans inf_le_left) q := by
    ext x
    rfl
  have hsum : (∑ i, holomorphicRestrict (j.trans inf_le_left) (f i) •
      HolomorphicModule.restrict _ (j.trans inf_le_left) (s i)) =
      holomorphicRestrict j (fiberParameter b inf_le_right) • t := by
    simpa only [map_sum, map_smulₛₗ, HolomorphicModule.restrict_restrict, hcomp] using ht
  have hr : holomorphicRestrict j (fiberParameter b inf_le_right) ⟨b, hv⟩ = 0 := by
    simpa using fiberParameter_zero b (show W ≤ _ from inf_le_right) hw
  intro i
  have hi := hs.2.minimalAt b |>.coeff_zero_of_dvd hs.1 (j.trans inf_le_left) hv
    (fun i ↦ holomorphicRestrict (j.trans inf_le_left) (f i))
    (holomorphicRestrict j (fiberParameter b inf_le_right)) hr t hsum i
  simpa using hi

end ComplexGeometry
