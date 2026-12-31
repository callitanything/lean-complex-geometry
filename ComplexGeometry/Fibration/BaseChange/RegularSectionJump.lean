module

public import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
public import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
public import ComplexGeometry.Sheaf.Module.Curve.GenericParameterKernel
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineDegreeZero
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineDimensions

/-!
# Jumps of the section dimension on regular fibers over a curve

The section dimension on a regular fiber is the rank of the direct image
plus the dimension of the parameter kernel in the first higher direct
image. The rank is constant on a connected curve, and the kernel vanishes
outside a closed discrete set. No condition is placed on singular fibers.

Both direct images are coherent on the whole base, including at critical
values. Hence the rank is the same on both sides of a critical value, and
the exceptional set does not accumulate there.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E M B : Type} {F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (L : LineCocycle E M ι)

theorem regularFiberSectionDimension_eq_zero_of_isEmpty (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : ∀ x, p x ≠ b) : regularFiberSectionDimension e hp L b hd = 0 := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  have : IsEmpty ↥(p ⁻¹' {b}) := ⟨fun x ↦ h x.val x.property⟩
  have : Subsingleton (L.pullback A.contMDiff_val).sections :=
    ⟨fun _ _ ↦ Subtype.ext (funext fun x ↦ isEmptyElim x)⟩
  exact finrank_zero_of_subsingleton

variable [T2Space M] [T2Space B]

theorem regularFiberSectionDimension_eq_cohomology (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    regularFiberSectionDimension e hp L b hd =
      finrank ℂ (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) 0) := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  have hs : IsDefiningSection (fiberDivisorSection hp b)
      (range (Subtype.val : ↥(p ⁻¹' {b}) → M)) := by
    rw [Subtype.range_val]
    exact isDefiningSection_fiberDivisorSection hp b hd
  have hcl : IsClosed (p ⁻¹' {b}) := isClosed_singleton.preimage hp.continuous
  exact ((hs.divisorCohomologyEquiv L A.contMDiff_val e hcl.isClosedEmbedding_subtypeVal
    A.injective_mfderiv_val 0).trans (L.pullback A.contMDiff_val).cohomologyZero).finrank_eq.symm

variable [PreconnectedSpace M] (hpr : IsProperMap p)

include hpr in
/-- The formula at a regular value `b` of a proper map that is not constantly `b`. -/
theorem regularFiberSectionDimension_eq_rank_add (b : B) (hn : ∃ x, p x ≠ b)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    regularFiberSectionDimension e hp L b hd =
      finrank (holomorphicGerms ℂ b) (moduleStalk (higherDirectImage hp L.moduleSheaf 0) b) +
        finrank ℂ (moduleParameterKernel (higherDirectImage hp L.moduleSheaf 1) b) := by
  have h := dense_fiberDivisorSection hp b hn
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
      (∀ b hd, r ≤ regularFiberSectionDimension e hp L b hd) ∧
      ∀ᶠ b in Filter.codiscrete B, ∀ hd, regularFiberSectionDimension e hp L b hd = r := by
  by_cases hc : ∃ x y, p x ≠ p y
  · obtain ⟨x,y,hxy⟩ := hc
    have hn (b : B) : ∃ z, p z ≠ b := by
      by_cases hx : p x = b
      · exact ⟨y,fun hy ↦ hxy (hx.trans hy.symm)⟩
      · exact ⟨x,hx⟩
    have hcoh := L.isCoherent.higherDirectImage hp hpr
    refine ⟨finrank (holomorphicGerms ℂ (p x))
      (moduleStalk (higherDirectImage hp L.moduleSheaf 0) (p x)),fun b hd ↦ ?_,?_⟩
    · rw [regularFiberSectionDimension_eq_rank_add e hp L hpr b (hn b),
        finrank_moduleStalk_eq_of_preconnected (hcoh 0) b (p x)]
      exact Nat.le_add_right _ _
    · filter_upwards [(hcoh 1).eventually_finrank_moduleParameterKernel_eq_zero] with b hb hd
      rw [regularFiberSectionDimension_eq_rank_add e hp L hpr b (hn b),
        finrank_moduleStalk_eq_of_preconnected (hcoh 0) b (p x), hb, add_zero]
  · push Not at hc
    have hz (b : B) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
        regularFiberSectionDimension e hp L b hd = 0 := by
      apply regularFiberSectionDimension_eq_zero_of_isEmpty
      intro x hx
      have he : p = fun _ ↦ b := funext fun y ↦ (hc y x).trans hx
      have hs := hd x hx
      rw [he, mfderiv_const] at hs
      obtain ⟨v,hv⟩ := hs (1 : ℂ)
      exact one_ne_zero (α := ℂ) hv.symm
    exact ⟨0,fun _ _ ↦ Nat.zero_le _,Eventually.of_forall hz⟩

include hpr in
/-- Either all regular fibers have a nonzero section, or those which do
lie over a closed discrete subset of the whole base. -/
theorem regularFiberSections_all_or_discrete :
    (∀ b hd, 1 ≤ regularFiberSectionDimension e hp L b hd) ∨
      (IsClosed {b | ∃ hd, 1 ≤ regularFiberSectionDimension e hp L b hd} ∧
        IsDiscrete {b | ∃ hd, 1 ≤ regularFiberSectionDimension e hp L b hd}) := by
  obtain ⟨r,hr,he⟩ := exists_generic_regularFiberSectionDimension e hp L hpr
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
    (h : regularFiberSectionDimension e hp L b hd = 0) :
    IsClosed {c | ∃ hc, 1 ≤ regularFiberSectionDimension e hp L c hc} ∧
      IsDiscrete {c | ∃ hc, 1 ≤ regularFiberSectionDimension e hp L c hc} := by
  rcases regularFiberSections_all_or_discrete e hp L hpr with ha | hs
  · have hb := ha b hd
    omega
  · exact hs

end ComplexGeometry
