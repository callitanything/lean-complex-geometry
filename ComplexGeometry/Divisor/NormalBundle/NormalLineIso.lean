module

public import ComplexGeometry.Divisor.NormalBundle.NormalLine
public import ComplexGeometry.Algebra.AlternatingForm.CovectorChange
public import ComplexGeometry.Divisor.Hypersurface.ImmersionAdjunction
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Invariance of the normal quotient under changes of line presentation
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace NormalProjection

variable {F E X M ι κ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

variable {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)
variable {K : LineCocycle F X κ}

/-- Postcompose the quotient with a holomorphic isomorphism. -/
def mapIso (f : L.Iso K) : NormalProjection E i K where
  project x := f.hom.val x • P.project x
  surjective x := surjective_smul_covector (P.surjective x) (f.ne_zero x)
  ker x := (LinearMap.ker_smul (P.project x) _ (f.ne_zero x)).trans (P.ker x)
  regular a z := by
    have hh := (L.mem_hom_iff_at_index K).mp f.hom.property a
    apply (hh.mul (P.regular a z)).congr_of_eventuallyEq
    filter_upwards [(L.domain _).isOpen.mem_nhds (L.mem_domain a)] with x hx
    have hn := L.factor_ne_zero (L.mem_domain x) hx
    simp only [Pi.mul_apply,normalChart,LinearMap.smul_apply,LinearMap.comp_apply,
      smul_eq_mul,LineCocycle.coeff]
    field_simp

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,F) ∞ X]
  (e : E ≃ₗ[ℂ] F × ℂ)

variable (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

include P e hinj in
theorem picardClass_eq : L.picardClass = (normalLine hi).picardClass := by
  have he := (P.adjunction e hi hinj).picardClass_eq
  rw [LineCocycle.picardClass_tensor] at he
  rw [normalLine_picardClass,← he,inv_mul_cancel_left]

include e hinj in
theorem nonempty_iff : Nonempty (NormalProjection E i L) ↔
    L.picardClass = (normalLine hi).picardClass := by
  refine ⟨fun ⟨P⟩ ↦ P.picardClass_eq e hi hinj,fun h ↦ ?_⟩
  obtain ⟨f⟩ := (LineCocycle.picardClass_eq_iff _ _).mp h.symm
  exact ⟨(normalLineProjection e hi hinj).mapIso f⟩

end NormalProjection

end ComplexGeometry
