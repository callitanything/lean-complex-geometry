module

public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexDeRham
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods

/-!
# Complex periods on integral homology

The real part of a period is the period of the real part, and likewise for
imaginary parts. All additive functions with complex values occur.
-/

@[expose] public noncomputable section

open Function IsManifold
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Singular TauCeti

/-- A complex-valued additive function from its real and imaginary parts. -/
def complexCharacters (G : Type*) [AddCommGroup G] :
    ((G →+ ℝ) × (G →+ ℝ)) ≃+ (G →+ ℂ) where
  toFun f := (Complex.ofRealAm.toAddMonoidHom.comp f.1) +
    ((AddMonoidHom.mulLeft Complex.I).comp (Complex.ofRealAm.toAddMonoidHom.comp f.2))
  invFun f := (Complex.reAddGroupHom.comp f,Complex.imAddGroupHom.comp f)
  left_inv f := by ext <;> simp
  right_inv f := by
    ext c
    apply Complex.ext <;> simp
  map_add' f g := by
    ext c
    simp
    ring

theorem complexCharacters_apply {G : Type*} [AddCommGroup G] (f g : G →+ ℝ) (c : G) :
    complexCharacters G (f,g) c = f c + Complex.I * g c := rfl

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable (E M) in
/-- The periods as an additive equivalence, by real and imaginary parts. -/
def complexPeriodAddEquiv (k : ℕ) : ComplexDeRham E M k ≃+ (IntegralHomology M k →+ ℂ) :=
  ((complexDeRhamParts E M k).toAddEquiv.trans
    ((deRhamPeriodEquiv E M k).toAddEquiv.prodCongr (deRhamPeriodEquiv E M k).toAddEquiv)).trans
      (complexCharacters _)

theorem complexPeriodAddEquiv_mk (k : ℕ) (φ : complexClosedForms E M k)
    (c : IntegralHomology M k) :
    complexPeriodAddEquiv E M k (Submodule.Quotient.mk φ) c =
      deRhamPeriodEquiv E M k (deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.reCLM φ)) c +
        Complex.I *
          deRhamPeriodEquiv E M k (deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.imCLM φ)) c :=
  rfl

variable (E M) in
/-- The periods of a complex de Rham class on integral homology, in every degree, on a σ-compact
Hausdorff smooth manifold with a finite-dimensional real model. The manifold need not be compact,
connected or oriented. The model and the manifold lie in `Type`. -/
def complexDeRhamPeriodEquiv (k : ℕ) :
    ComplexDeRham E M k ≃ₗ[ℂ] (IntegralHomology M k →+ ℂ) where
  __ := complexPeriodAddEquiv E M k
  map_smul' z a := by
    obtain ⟨φ,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    apply AddMonoidHom.ext
    intro c
    change complexPeriodAddEquiv E M k (Submodule.Quotient.mk (z • φ)) c =
      z * complexPeriodAddEquiv E M k (Submodule.Quotient.mk φ) c
    rw [complexPeriodAddEquiv_mk,complexPeriodAddEquiv_mk,complexClosedCoeff_re_smul,complexClosedCoeff_im_smul]
    simp only [map_add,map_smul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
    generalize deRhamPeriodEquiv E M k _ c = u
    generalize deRhamPeriodEquiv E M k _ c = w
    apply Complex.ext
    · simp
      ring
    · simp

/-- The real and imaginary parts of the periods are those of the parts. -/
theorem complexDeRhamPeriodEquiv_apply (k : ℕ) (a : ComplexDeRham E M k)
    (c : IntegralHomology M k) :
    complexDeRhamPeriodEquiv E M k a c =
      deRhamPeriodEquiv E M k (complexDeRhamParts E M k a).1 c +
        Complex.I * deRhamPeriodEquiv E M k (complexDeRhamParts E M k a).2 c := rfl

end ComplexGeometry
