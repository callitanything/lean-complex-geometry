module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Abelian.Exact
public import ComplexGeometry.Divisor.Reduced.ReducedGermKernel
public import ComplexGeometry.Divisor.Structure.DivisorStalk

/-!
# Restriction of a line from a reduced divisor along a finite map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open holomorphicGerms

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (K : LineCocycle E M κ)

namespace IsReducedSection

variable (hr : L.IsReducedSection s (range i))

include hr in
theorem contractSection_comp_pullbackUnit :
    (contractSection s K).moduleMap ≫ K.pullbackUnit hi = 0 := by
  ext U a
  change (L.homLine K).sectionsOn (unop U) at a
  change (K.pullbackUnit hi).val.app U ((contractSection s K).mapOn (unop U) a) = 0
  apply (K.pullbackUnit_eq_zero_iff hi _).mpr
  intro y hy
  rw [Hom.mapOn_apply,contractSection_apply,(hr.eq_zero_iff y.val).mpr hy,zero_mul]

/-- Restrict a line on the image divisor to the source. -/
def divisorPullback : divisorModule s K ⟶ (holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf :=
  cokernel.desc _ (K.pullbackUnit hi) (hr.contractSection_comp_pullbackUnit hi K)

theorem divisorProjection_comp_divisorPullback :
    divisorProjection s K ≫ hr.divisorPullback hi K = K.pullbackUnit hi :=
  cokernel.π_desc _ _ _

theorem divisorPullback_comp_projection :
    hr.divisorPullback hi K ≫ cokernel.π (K.pullbackUnit hi) = 0 := by
  rw [← cancel_epi (divisorProjection s K),← Category.assoc,divisorProjection_comp_divisorPullback,
    cokernel.condition,comp_zero]

def pullbackSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk _ _ (hr.divisorPullback_comp_projection hi K)

theorem exact_pullbackSequence : (hr.pullbackSequence hi K).Exact := by
  let S := ShortComplex.mk _ _ (cokernel.condition (K.pullbackUnit hi))
  let e : S ⟶ hr.pullbackSequence hi K :=
    ShortComplex.homMk (divisorProjection s K) (𝟙 _) (𝟙 _)
      ((hr.divisorProjection_comp_divisorPullback hi K).trans (Category.comp_id _).symm)
      ((Category.id_comp S.g).trans (Category.comp_id _).symm)
  have : Epi e.τ₁ := inferInstanceAs (Epi (divisorProjection s K))
  have : IsIso e.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
  have : Mono e.τ₃ := inferInstanceAs (Mono (𝟙 S.X₃))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mp
    (ShortComplex.exact_cokernel (K.pullbackUnit hi))

end IsReducedSection

end LineCocycle

end ComplexGeometry
