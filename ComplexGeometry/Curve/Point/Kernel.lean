module

public import ComplexGeometry.LineBundle.Sheaf.HomSheaf
public import ComplexGeometry.Curve.Point.Section
public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.LineBundle.Tensor.Evaluation
import ComplexGeometry.Divisor.Multiplicity.OrderPullback
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Curve.Divisor.ZeroDivisorComparison
import ComplexGeometry.LineBundle.Section.Identity

/-!
# The kernel of evaluation at a reduced point

Multiplication by a section having a single simple zero identifies the
Hom line with sections vanishing there. This holds on arbitrary opens,
including disconnected ones and those missing the marked point.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

section

variable {E ι κ : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (K : LineCocycle E M κ)

/-- Evaluate a variable homomorphism on a fixed section. -/
def contractSection : (L.homLine K).Hom K :=
  (((L.homLine K).tensorComm L).trans (L.tensorHomIso K)).toHomLine.sectionsEquiv s

@[simp] theorem contractSection_apply (x : M) : (contractSection s K).val x = s.val x := by
  simp [contractSection, Iso.sectionsEquiv_apply, Iso.toHomLine_apply,
    Iso.trans_hom_apply, tensorHomIso_apply, tensorComm, isoOfFactorEq]

theorem contractSection_mapOn (U : Opens M) (a : (L.homLine K).sectionsOn U) :
    (contractSection s K).mapOn U a =
      (show (L.restrict U).Hom (K.restrict U) from a).mapSections (L.toOpen U s) := by
  apply Subtype.ext
  funext x
  rw [Hom.mapOn_apply, contractSection_apply]
  change s.val x.val * a.val x = a.val x * s.val x.val
  exact mul_comm _ _

end

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {b : B}

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem IsPointSection.injective_contractSection_mapOn (h : IsPointSection s b)
    (K : LineCocycle ℂ B κ) (U : Opens B) :
    Function.Injective ((contractSection s K).mapOn U) := by
  have : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have hd : Dense {x : U | (L.toOpen U s).val x ≠ 0} := by
    apply ((dense_compl_singleton b).preimage U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap).mono
    intro x hx
    exact h.away x.val (by simpa using hx)
  intro a d he
  apply ((L.homLine K).restrict U).eq_of_dense hd
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Hom.mapOn_apply, contractSection_apply] at hh
  exact mul_left_cancel₀ hx hh

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem IsPointSection.mono_contractSection (h : IsPointSection s b)
    (K : LineCocycle ℂ B κ) :
    Mono (contractSection s K).moduleMap := by
  constructor
  intro Z f g he
  ext U t
  apply h.injective_contractSection_mapOn K (unop U)
  have hh := congrArg (fun q ↦ q.val.app U t) he
  exact hh

theorem IsPointSection.mem_range_contractSection_iff (h : IsPointSection s b)
    {U : Opens B} (t : K.sectionsOn U) :
    (∃ a : (L.homLine K).sectionsOn U, (contractSection s K).mapOn U a = t) ↔
      ∀ hb : b ∈ U, t.val ⟨b, hb⟩ = 0 := by
  have : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have hd : Dense {x : U | (L.toOpen U s).val x ≠ 0} := by
    apply ((dense_compl_singleton b).preimage U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap).mono
    intro x hx
    exact h.away x.val (by simpa using hx)
  have he : (∃ a : (L.homLine K).sectionsOn U, (contractSection s K).mapOn U a = t) ↔
      DividesSection (L.toOpen U s) t := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      exact (contractSection_mapOn s K U a).symm.trans ha
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      exact (contractSection_mapOn s K U a).trans ha
  rw [he, dividesSection_iff_vanishingOrder_le hd]
  constructor
  · intro hh hb
    have hn : (K.restrict U).vanishingOrder t ⟨b, hb⟩ ≠ 0 := by
      have ho := hh ⟨b, hb⟩
      rw [vanishingOrder_toOpen, h.simple] at ho
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ho)
    exact not_not.mp (fun hz ↦ hn (((K.restrict U).vanishingOrder_eq_zero t).mpr hz))
  · intro ht x
    by_cases hx : x.val = b
    · have hz := ht (hx ▸ x.property)
      rw [vanishingOrder_toOpen, hx, h.simple]
      apply Order.one_le_iff_ne_zero.mpr
      intro hzero
      apply ((K.restrict U).vanishingOrder_eq_zero t).mp hzero
      have he : (⟨b, hx ▸ x.property⟩ : U) = x := Subtype.ext hx.symm
      rw [← he]
      exact hz
    · rw [vanishingOrder_toOpen, (L.vanishingOrder_eq_zero s).mpr (h.away x.val hx)]
      exact zero_le

end ComplexGeometry.LineCocycle
