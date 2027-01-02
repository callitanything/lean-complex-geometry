module

import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberValue
import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothValueScalar
import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberCoefficients
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# A local basis remains independent on a smooth fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b})]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hi' : ∀ z : ↥(p ⁻¹' {b}), Injective
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : ↥(p ⁻¹' {b}) → M) z))

include hd hi'

variable {D : Opens B} (hb : b ∈ D)

variable [PreconnectedSpace M] [T2Space M]
  (hn : ∃ x, p x ≠ b) (hpr : IsProperMap p)
  {I : Type} [Fintype I]
  {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

include hn hpr hb hi

set_option backward.isDefEq.respectTransparency false in
theorem linearIndependent_smoothFiberValue (hs : HolomorphicModule.IsFreeTuple s) :
    LinearIndependent ℂ (fun i ↦
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let f (j : I) : HolomorphicFunction ℂ D := ⟨fun _ ↦ c j, contMDiff_const⟩
  have hz : (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb
      (∑ j, f j • s j) = 0 := by
    rw [map_sum]
    calc
      _ = ∑ j, c j • (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact holomorphicFirstGerm_const_smul hp b hb hi (c j) (s j)
      _ = 0 := hc
  have hl : localFiberValue hp b hb (∑ j, f j • s j) = 0 :=
    (smoothFiberValue_eq_zero_iff hp b hi hd hi' hb _).mp hz
  exact coeff_zero_of_localFiberValue hp b hb hn hpr hs f hl i

end ComplexGeometry
