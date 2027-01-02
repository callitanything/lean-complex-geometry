module

public import ComplexGeometry.Topology.Cohomology.DeRhamCup.Complex
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPullback
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Manifold.DeRham.Wedge
import ComplexGeometry.Topology.Cohomology.DeRhamCup.Comparison

/-!
# Products of de Rham classes

The exterior product of closed forms gives a product on de Rham cohomology, with real and with
complex values. The de Rham homomorphism sends it to the cup product, and it commutes with
pullback by smooth maps. The manifolds are Hausdorff and σ-compact with a finite-dimensional model,
because the product is defined through the de Rham theorem. They need not be compact.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory MonoidalCategory
open TauCeti
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Real

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The product of two real de Rham classes. On classes of closed forms it is given by the exterior
product (`deRhamProduct_mk`). It is defined by the cup product and the de Rham theorem. A
definition on representatives would need no hypothesis on the topology of the manifold, but also a
separate proof that the class does not depend on them. -/
def deRhamProduct (k l : ℕ) : deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M l →ₗ[ℝ]
    deRhamCohomology I M (k + l) :=
  (((TopCat.of M).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom
    k l (k + l) rfl).compl₁₂ (deRhamHom I M k) (deRhamHom I M l)).compr₂
      (LinearEquiv.ofBijective _ (bijective_deRhamHom I M (k + l))).symm.toLinearMap

variable {I M}

/-- The de Rham homomorphism sends the product to the cup product. -/
theorem deRhamHom_product {k l : ℕ} (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    deRhamHom I M (k + l) (deRhamProduct I M k l a b) =
      (TopCat.of M).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom
        k l (k + l) rfl (deRhamHom I M k a) (deRhamHom I M l b) :=
  (LinearEquiv.ofBijective _ (bijective_deRhamHom I M (k + l))).apply_symm_apply _

/-- The product of the classes of two closed forms is the class of their exterior product. -/
theorem deRhamProduct_mk {k l : ℕ} (φ : closedForms I M k) (ψ : closedForms I M l) :
    deRhamProduct I M k l (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      deRhamCohomology.mk I (k + l) ⟨SmoothForm.wedge φ.val ψ.val,
        SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩ :=
  (bijective_deRhamHom I M (k + l)).injective ((deRhamHom_product _ _).trans
    (deRhamHom_wedge φ ψ).symm)

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Pullback by a smooth map preserves products of de Rham classes. -/
theorem deRhamProduct_map {f : M → N} (hf : ContMDiff I J ∞ f) {k l : ℕ}
    (a : deRhamCohomology J N k) (b : deRhamCohomology J N l) :
    deRhamCohomology.map f hf (k + l) (deRhamProduct J N k l a b) =
      deRhamProduct I M k l (deRhamCohomology.map f hf k a) (deRhamCohomology.map f hf l b) := by
  apply (bijective_deRhamHom I M (k + l)).injective
  rw [deRhamHom_map, deRhamHom_product, deRhamHom_product, deRhamHom_map, deRhamHom_map]
  exact (TopCat.singularCup_naturality _ _ _ _ _ _ _ _ _ _).symm

end Real

section Complex

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

variable (E M) in
/-- The value of the product of two complex de Rham classes, by real and imaginary parts. This is
auxiliary, and `complexDeRhamProduct` is the product. -/
def complexProductValue (k l : ℕ) (a : ComplexDeRham E M k) (b : ComplexDeRham E M l) :
    ComplexDeRham E M (k + l) :=
  let P (m n : ℕ) := deRhamProduct 𝓘(ℝ, E) M m n
  let x := complexDeRhamParts E M k a
  let y := complexDeRhamParts E M l b
  (complexDeRhamParts E M (k + l)).symm
    (P k l x.1 y.1 - P k l x.2 y.2, P k l x.1 y.2 + P k l x.2 y.1)

/-- The value on the classes of two closed forms. -/
theorem complexProductValue_mk {k l : ℕ} (φ : complexClosedForms E M k)
    (ψ : complexClosedForms E M l) :
    complexProductValue E M k l (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk (complexClosedWedge φ ψ) := by
  apply (complexDeRhamParts E M (k + l)).injective
  rw [complexProductValue, LinearEquiv.apply_symm_apply, complexDeRhamParts_mk,
    complexDeRhamParts_mk, complexDeRhamParts_mk]
  simp only [deRhamProduct_mk]
  refine Prod.ext ?_ ?_
  · refine (map_sub (deRhamCohomology.mk 𝓘(ℝ, E) (k + l)) _ _).symm.trans (congrArg _ ?_)
    exact Subtype.ext (re_wedgeWith_mul φ.val ψ.val).symm
  · refine (map_add (deRhamCohomology.mk 𝓘(ℝ, E) (k + l)) _ _).symm.trans (congrArg _ ?_)
    exact Subtype.ext (im_wedgeWith_mul φ.val ψ.val).symm

variable (E M) in
/-- The product of two complex de Rham classes. On classes of closed forms it is given by the
exterior product (`complexDeRhamProduct_mk`). -/
def complexDeRhamProduct (k l : ℕ) : ComplexDeRham E M k →ₗ[ℂ] ComplexDeRham E M l →ₗ[ℂ]
    ComplexDeRham E M (k + l) :=
  LinearMap.mk₂ ℂ (complexProductValue E M k l)
    (fun a a' b ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ a'
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← Submodule.Quotient.mk_add]
      simp only [complexProductValue_mk]
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (LinearMap.map_add₂ _ φ.val φ'.val ψ.val)))
    (fun z a b ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← Submodule.Quotient.mk_smul]
      simp only [complexProductValue_mk]
      rw [← Submodule.Quotient.mk_smul, complexClosedWedge_smul_left])
    (fun a b b' ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨ψ', rfl⟩ := Submodule.Quotient.mk_surjective _ b'
      rw [← Submodule.Quotient.mk_add]
      simp only [complexProductValue_mk]
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (map_add _ ψ.val ψ'.val)))
    (fun z a b ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← Submodule.Quotient.mk_smul]
      simp only [complexProductValue_mk]
      rw [← Submodule.Quotient.mk_smul, complexClosedWedge_smul_right])

/-- The product of the classes of two closed forms is the class of their exterior product. -/
theorem complexDeRhamProduct_mk {k l : ℕ} (φ : complexClosedForms E M k)
    (ψ : complexClosedForms E M l) :
    complexDeRhamProduct E M k l (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk (complexClosedWedge φ ψ) :=
  complexProductValue_mk φ ψ

/-- The real and imaginary parts of a product. -/
theorem complexDeRhamParts_product {k l : ℕ} (a : ComplexDeRham E M k) (b : ComplexDeRham E M l) :
    complexDeRhamParts E M (k + l) (complexDeRhamProduct E M k l a b) =
      (deRhamProduct 𝓘(ℝ, E) M k l (complexDeRhamParts E M k a).1 (complexDeRhamParts E M l b).1 -
        deRhamProduct 𝓘(ℝ, E) M k l (complexDeRhamParts E M k a).2 (complexDeRhamParts E M l b).2,
      deRhamProduct 𝓘(ℝ, E) M k l (complexDeRhamParts E M k a).1 (complexDeRhamParts E M l b).2 +
        deRhamProduct 𝓘(ℝ, E) M k l (complexDeRhamParts E M k a).2
          (complexDeRhamParts E M l b).1) :=
  (complexDeRhamParts E M (k + l)).apply_symm_apply _

/-- The complex de Rham homomorphism sends the product to the cup product. -/
theorem complexDeRhamHom_product {k l : ℕ} (a : ComplexDeRham E M k) (b : ComplexDeRham E M l) :
    complexDeRhamHom E M (k + l) (complexDeRhamProduct E M k l a b) =
      complexCup M k l (complexDeRhamHom E M k a) (complexDeRhamHom E M l b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [complexDeRhamProduct_mk]
  exact complexDeRhamHom_wedge φ ψ

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {f : N → M} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f)

/-- Pullback by a smooth map preserves products of complex de Rham classes. -/
theorem complexDeRhamPullback_product {k l : ℕ} (a : ComplexDeRham E M k)
    (b : ComplexDeRham E M l) :
    complexDeRhamPullback hf (k + l) (complexDeRhamProduct E M k l a b) =
      complexDeRhamProduct F N k l (complexDeRhamPullback hf k a)
        (complexDeRhamPullback hf l b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [complexDeRhamProduct_mk, complexDeRhamPullback_mk, complexDeRhamPullback_mk,
    complexDeRhamPullback_mk, complexDeRhamProduct_mk]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  change (SmoothForm.mpullback f hf (SmoothForm.wedgeWith _ φ.val ψ.val)).val =
    (SmoothForm.wedgeWith _ (SmoothForm.mpullback f hf φ.val) (SmoothForm.mpullback f hf ψ.val)).val
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_wedgeWith]

/-- The complex de Rham homomorphism commutes with pullback by smooth maps. -/
theorem complexDeRhamHom_pullback (k : ℕ) (a : ComplexDeRham E M k) :
    complexDeRhamHom F N k (complexDeRhamPullback hf k a) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) k
        (complexDeRhamHom E M k a) := by
  have h (z : ℂ) (b : deRhamCohomology 𝓘(ℝ, E) M k) :
      toComplexValues N k z (deRhamHom 𝓘(ℝ, F) N k (deRhamCohomology.map f hf k b)) =
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) k
          (toComplexValues M k z (deRhamHom 𝓘(ℝ, E) M k b)) := by
    rw [deRhamHom_map]
    exact TopCat.singularCohomologyValueMap_singularCohomologyMap_apply _ ℝ _ k _
  change toComplexValues N k 1 (deRhamHom 𝓘(ℝ, F) N k (complexDeRhamParts F N k _).1) +
    toComplexValues N k Complex.I (deRhamHom 𝓘(ℝ, F) N k (complexDeRhamParts F N k _).2) =
      TopCat.singularCohomologyMap _ k (toComplexValues M k 1 _ + toComplexValues M k Complex.I _)
  rw [complexDeRhamParts_pullback, map_add]
  exact congrArg₂ (· + ·) (h 1 _) (h Complex.I _)

end Complex

end ComplexGeometry.Singular
