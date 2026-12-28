module

public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.EulerClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# The tautological covector

Over a punctured dual bundle the pullback of the original bundle admits
a canonical quotient to the trivial line.
-/

@[expose] public noncomputable section

open Bundle FiberBundle Module TauCeti Function

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- The space of nonzero complex covectors in the dual bundle. -/
abbrev PuncturedDual :=
  ↥(zeroSectionCompl (F →L[ℂ] ℂ) (fun b ↦ E b →L[ℂ] Trivial B ℂ b))

namespace PuncturedDual

/-- The map to the original base. -/
abbrev proj : C(PuncturedDual F E, B) :=
  zeroSectionComplProj (F →L[ℂ] ℂ) (fun b ↦ E b →L[ℂ] Trivial B ℂ b)

/-- The universal covector on the pullback of `E`. -/
def eval (z : PuncturedDual F E) :
    ((proj F E) *ᵖ E) z →L[ℂ] Trivial (PuncturedDual F E) ℂ z := z.val.snd

theorem surjective_eval (z : PuncturedDual F E) : Surjective (eval F E z) := by
  have h : eval F E z ≠ 0 := mem_zeroSectionCompl.mp z.property
  obtain ⟨v, hv⟩ : ∃ v, eval F E z v ≠ 0 := by
    by_contra! hn
    exact h (ContinuousLinearMap.ext hn)
  intro c
  refine ⟨((c : ℂ) / eval F E z v) • v, ?_⟩
  rw [map_smul]
  exact div_mul_cancel₀ _ hv

theorem continuous_eval [FiniteDimensional ℂ F] :
    Continuous fun z ↦ TotalSpace.mk' (F →L[ℂ] ℂ) z (eval F E z) := by
  apply (continuous_hom_bundle_iff (eval F E)).mpr
  let V := (proj F E) *ᵖ E
  have ht : Continuous (fun v : TotalSpace F V ↦ v.proj.val) :=
    continuous_subtypeVal.comp (Pullback.continuous_proj F E (proj F E))
  have h := ht.clm_bundle_apply (Pullback.continuous_lift F E (proj F E))
  exact (Trivial.isInducing_toProd _ _).continuous_iff.mpr
    ((Pullback.continuous_proj F E (proj F E)).prodMk
      ((Trivial.homeomorphProd B ℂ).continuous.comp h).snd)

end PuncturedDual

end ComplexGeometry
