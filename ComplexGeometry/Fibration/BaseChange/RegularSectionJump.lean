module

import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.Sheaf.Module.Curve.GenericParameterKernel
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineDegreeZero
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineDimensions
import ComplexGeometry.Sheaf.DirectImage.Vanishing.ZeroImage
import ComplexGeometry.Manifold.Submersion.Kernel
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage
import ComplexGeometry.Sheaf.Module.Curve.StalkIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Jumps of the section dimension on regular fibers over a curve

The section dimension on a regular fiber is the rank of the direct image
plus the dimension of the parameter kernel in the first higher direct
image. The rank is constant on a connected curve, and the kernel vanishes
outside a closed discrete set. No condition is placed on singular fibers.

Both direct images are coherent on the whole base, including at critical
values. Hence the rank is the same on both sides of a critical value, and
the exceptional set does not accumulate there. The model and manifolds are in `Type`
as required by the comparison of fiber cohomology with the direct images.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E M B : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (L : LineCocycle E M ι)

variable [T2Space M] [T2Space B]

theorem regularFiberSectionDimension_eq_cohomology (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    regularFiberSectionDimension hp L b hd =
      finrank ℂ (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) 0) := by
  classical
  by_cases hn : Nonempty ↥(p ⁻¹' {b})
  · let x := Classical.choice hn
    let d : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x
    have hs : Surjective d := hd x x.property
    obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod d hs
    let A := regularFiberAtlas e hp b hd
    let := A.chartedSpace
    let := A.isManifold
    have hs : IsDefiningSection (fiberDivisorSection hp b)
        (range (Subtype.val : ↥(p ⁻¹' {b}) → M)) := by
      rw [Subtype.range_val]
      exact isDefiningSection_fiberDivisorSection hp b hd
    have hcl : IsClosed (p ⁻¹' {b}) := isClosed_singleton.preimage hp.continuous
    rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq hp L b hd A]
    exact ((hs.divisorCohomologyEquiv L A.contMDiff_val hcl.isClosedEmbedding_subtypeVal
      A.injective_mfderiv_val 0).trans (L.pullback A.contMDiff_val).cohomologyZero).finrank_eq.symm
  · have hempty : ∀ x, p x ≠ b := fun x hx ↦ hn ⟨⟨x, hx⟩⟩
    have hi (x : M) : Subsingleton (moduleStalk (divisorModule (fiberDivisorSection hp b) L) x) :=
      (isDivisorLine_divisorModule L (fiberDivisorSection hp b)).subsingleton
        (fun hz ↦ hempty x ((fiberDivisorSection_zero_iff hp b x).mp hz))
    have hz := isZero_of_subsingleton_moduleStalk hi
    have := subsingleton_moduleCohomology_of_isZero hz 0
    rw [regularFiberSectionDimension_eq_zero_of_isEmpty hp L b hd hempty,
      finrank_zero_of_subsingleton]

variable (hpr : IsProperMap p)

include hpr in
/-- The dimension formula at a regular value of a proper map. -/
theorem regularFiberSectionDimension_eq_rank_add (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    regularFiberSectionDimension hp L b hd =
      finrank (holomorphicGerms ℂ b) (moduleStalk (higherDirectImage hp L.moduleSheaf 0) b) +
        finrank ℂ (moduleParameterKernel (higherDirectImage hp L.moduleSheaf 1) b) := by
  have h := (isDefiningSection_fiberDivisorSection hp b hd).dense_ne_zero
  rw [regularFiberSectionDimension_eq_cohomology, finrank_fiberLineCohomology hp b L h hpr 0,
    finrank_moduleParameterKernel_zeroImage hp b L h, add_zero]

variable [PreconnectedSpace B]

include hpr in
/-- A lower bound for the dimension on all regular fibers is attained at
the regular values outside a closed discrete set. The regular values are
themselves codiscrete by `eventually_regularValue_curve`. For a constant
map every fiber over a regular value is empty, and the bound is zero. -/
theorem exists_generic_regularFiberSectionDimension :
    ∃ r : ℕ,
      (∀ b hd, r ≤ regularFiberSectionDimension hp L b hd) ∧
      ∀ᶠ b in Filter.codiscrete B, ∀ hd, regularFiberSectionDimension hp L b hd = r := by
  rcases isEmpty_or_nonempty B with he | hn
  · let := he
    exact ⟨0, fun b ↦ isEmptyElim b, Filter.Eventually.of_forall fun b ↦ isEmptyElim b⟩
  · let b₀ := Classical.choice hn
    have hcoh := L.isCoherent.higherDirectImage hp hpr
    refine ⟨finrank (holomorphicGerms ℂ b₀)
      (moduleStalk (higherDirectImage hp L.moduleSheaf 0) b₀), fun b hd ↦ ?_, ?_⟩
    · rw [regularFiberSectionDimension_eq_rank_add hp L hpr b,
        finrank_moduleStalk_eq_of_preconnected (hcoh 0) b b₀]
      exact Nat.le_add_right _ _
    · filter_upwards [(hcoh 1).eventually_finrank_moduleParameterKernel_eq_zero] with b hb hd
      rw [regularFiberSectionDimension_eq_rank_add hp L hpr b,
        finrank_moduleStalk_eq_of_preconnected (hcoh 0) b b₀, hb, add_zero]

include hpr in
/-- Either all regular fibers have a nonzero section, or those which do
lie over a closed discrete subset of the whole base. -/
theorem regularFiberSections_all_or_discrete :
    (∀ b hd, 1 ≤ regularFiberSectionDimension hp L b hd) ∨
      (IsClosed {b | ∃ hd, 1 ≤ regularFiberSectionDimension hp L b hd} ∧
        IsDiscrete {b | ∃ hd, 1 ≤ regularFiberSectionDimension hp L b hd}) := by
  obtain ⟨r,hr,he⟩ := exists_generic_regularFiberSectionDimension hp L hpr
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · right
    apply compl_mem_codiscrete_iff.mp
    filter_upwards [he] with b hb
    rintro ⟨hd,h⟩
    rw [hb hd] at h
    exact Nat.not_succ_le_zero 0 h
  · exact Or.inl fun b hd ↦ Nat.succ_le_of_lt (hpos.trans_le (hr b hd))

include hpr in
/-- One regular fiber without nonzero sections suffices for the second
alternative. The set is closed and discrete in `B`, also near critical values. -/
theorem closed_discrete_regularFiberSections_of_eq_zero {b : B}
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : regularFiberSectionDimension hp L b hd = 0) :
    IsClosed {c | ∃ hc, 1 ≤ regularFiberSectionDimension hp L c hc} ∧
      IsDiscrete {c | ∃ hc, 1 ≤ regularFiberSectionDimension hp L c hc} := by
  rcases regularFiberSections_all_or_discrete hp L hpr with ha | hs
  · have hb := ha b hd
    omega
  · exact hs

end ComplexGeometry
