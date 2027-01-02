module

public import ComplexGeometry.Curve.Divisor.Dual.DivisorDualSections
public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
public import ComplexGeometry.Curve.Divisor.WeilComparison
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sheaf

/-!
# The dual sections for a line represented by a divisor

A specified isomorphism from the divisor line fixes the comparison of
the differentials with morphisms to the canonical line. On the regular
set the coefficient transforms by division by the isomorphism.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T1Space B] (D : Function.locallyFinsupp B ℤ)

def differentialSectionsEquivHom :
    differentialSections (-toWeil D) ⊤ ≃ₗ[ℂ] (line D).Hom (canonicalLine ℂ B) := by
  classical
  let f : differentialSections (-toWeil D) ⊤ → (line D).Hom (canonicalLine ℂ B) :=
    fun η ↦ (existsUnique_hom_of_differentialSection D η).exists.choose
  let g : (line D).Hom (canonicalLine ℂ B) → differentialSections (-toWeil D) ⊤ :=
    fun s ↦ (existsUnique_differentialSection_of_hom D s).exists.choose
  have hf (η) : EqOn (f η).val
      (oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η)) (regularSet D) :=
    (existsUnique_hom_of_differentialSection D η).exists.choose_spec
  have hg (s) : EqOn s.val
      (oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) (g s))) (regularSet D) :=
    (existsUnique_differentialSection_of_hom D s).exists.choose_spec
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }
  · intro η θ
    apply (existsUnique_hom_of_differentialSection D (η + θ)).unique
    · exact hf (η + θ)
    · intro x hx
      change (f η).val x + (f θ).val x = _
      rw [hf η hx, hf θ hx]
      simp only [map_add, Pi.add_apply]
  · intro c η
    apply (existsUnique_hom_of_differentialSection D (c • η)).unique
    · exact hf (c • η)
    · intro x hx
      change c * (f η).val x = _
      rw [hf η hx]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  · intro η
    apply (existsUnique_differentialSection_of_hom D (f η)).unique
    · exact hg (f η)
    · exact hf η
  · intro s
    apply (existsUnique_hom_of_differentialSection D (g s)).unique
    · exact hf (g s)
    · exact hg s

theorem differentialSectionsEquivHom_apply (η : differentialSections (-toWeil D) ⊤)
    {x : B} (hx : D x = 0) :
    (differentialSectionsEquivHom D η).val x =
      oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η) x := by
  exact (existsUnique_hom_of_differentialSection D η).exists.choose_spec hx

variable {ι : Type*} {L : LineCocycle ℂ B ι} (e : (line D).Iso L)

def differentialSectionsEquivHomOfIso (e : (line D).Iso L) :
    differentialSections (-toWeil D) ⊤ ≃ₗ[ℂ] L.Hom (canonicalLine ℂ B) := by
  exact (differentialSectionsEquivHom D).trans
    ((e.homLineCongr (canonicalLine ℂ B)).sectionsEquivComplex)

theorem differentialSectionsEquivHomOfIso_apply (η : differentialSections (-toWeil D) ⊤)
    {x : B} (hx : D x = 0) :
    (differentialSectionsEquivHomOfIso D e η).val x =
      oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η) x / e.hom.val x := by
  change (((e.homLineCongr (canonicalLine ℂ B)).sectionsEquiv
    (differentialSectionsEquivHom D η)).val x) = _
  rw [e.homLineCongr_apply, differentialSectionsEquivHom_apply D η hx]

end ComplexGeometry.CurveDivisor
