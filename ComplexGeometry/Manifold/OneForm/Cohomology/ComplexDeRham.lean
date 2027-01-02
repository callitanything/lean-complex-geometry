module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# De Rham cohomology with complex values

Closed complex-valued smooth forms modulo exact ones. The real and
imaginary parts identify this quotient with two copies of real de Rham
cohomology, so the periods on integral homology give all complex values.
-/

@[expose] public noncomputable section

open Function Set IsManifold
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TauCeti

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The exterior derivative of complex-valued forms is complex linear. -/
def complexExtDeriv (k : ℕ) :
    SmoothForm 𝓘(ℝ,E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ,E) M ℂ (k + 1) where
  toFun := mextDerivₗ 𝓘(ℝ,E) k
  map_add' := map_add _
  map_smul' c φ := SmoothForm.mextDerivₗ_smul c φ

/-- Closed smooth forms with complex values. -/
def complexClosedForms (k : ℕ) : Submodule ℂ (SmoothForm 𝓘(ℝ,E) M ℂ k) :=
  LinearMap.ker (complexExtDeriv E M k)

/-- Exact smooth forms with complex values, zero in degree zero. -/
def complexExactForms : (k : ℕ) → Submodule ℂ (SmoothForm 𝓘(ℝ,E) M ℂ k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (complexExtDeriv E M k)

/-- The additive group of closed forms, given directly because its search is long. -/
instance (k : ℕ) : AddCommGroup (complexClosedForms E M k) := Submodule.addCommGroup _

/-- The two scalar actions on closed forms are compatible. -/
instance (k : ℕ) : IsScalarTower ℝ ℂ (complexClosedForms E M k) :=
  Submodule.isScalarTower _

/-- De Rham cohomology with complex values. -/
abbrev ComplexDeRham (k : ℕ) :=
  complexClosedForms E M k ⧸ (complexExactForms E M k).comap (complexClosedForms E M k).subtype

variable {E M}

section Parts

variable {k : ℕ}

/-- A real-linear map of coefficients sends closed forms to closed forms. -/
def complexClosedCoeff (L : ℂ →L[ℝ] ℝ) :
    complexClosedForms E M k →ₗ[ℝ] closedForms 𝓘(ℝ,E) M k where
  toFun φ := ⟨SmoothForm.mapCoeff L φ.val, by
    have h : mextDerivₗ 𝓘(ℝ,E) k φ.val = 0 := φ.property
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero,SmoothForm.mextDerivₗ_mapCoeff,h,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r φ := Subtype.ext ((SmoothForm.mapCoeff L).map_smul r φ.val)

theorem complexClosedCoeff_apply (L : ℂ →L[ℝ] ℝ) (φ : complexClosedForms E M k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ,E) x) :
    (complexClosedCoeff L φ).val.val x v = L (φ.val.val x v) := by
  change (SmoothForm.mapCoeff L φ.val).val x v = _
  rw [SmoothForm.coe_mapCoeff]
  exact RoughForm.mapCoeff_apply L φ.val.val x v

theorem complexClosedCoeff_re_smul (z : ℂ) (φ : complexClosedForms E M k) :
    complexClosedCoeff Complex.reCLM (z • φ) =
      z.re • complexClosedCoeff Complex.reCLM φ + (-z.im) • complexClosedCoeff Complex.imCLM φ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext v
  refine (complexClosedCoeff_apply _ _ x v).trans ((Complex.mul_re z (φ.val.val x v)).trans ?_)
  change _ = z.re * (complexClosedCoeff Complex.reCLM φ).val.val x v +
    (-z.im) * (complexClosedCoeff Complex.imCLM φ).val.val x v
  rw [complexClosedCoeff_apply,complexClosedCoeff_apply]
  change _ = z.re * (φ.val.val x v).re + (-z.im) * (φ.val.val x v).im
  ring

theorem complexClosedCoeff_im_smul (z : ℂ) (φ : complexClosedForms E M k) :
    complexClosedCoeff Complex.imCLM (z • φ) =
      z.re • complexClosedCoeff Complex.imCLM φ + z.im • complexClosedCoeff Complex.reCLM φ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext v
  refine (complexClosedCoeff_apply _ _ x v).trans ((Complex.mul_im z (φ.val.val x v)).trans ?_)
  change _ = z.re * (complexClosedCoeff Complex.imCLM φ).val.val x v +
    z.im * (complexClosedCoeff Complex.reCLM φ).val.val x v
  rw [complexClosedCoeff_apply,complexClosedCoeff_apply]
  rfl

theorem mapCoeff_mem_exactForms (L : ℂ →L[ℝ] ℝ) {φ : SmoothForm 𝓘(ℝ,E) M ℂ k}
    (h : φ ∈ complexExactForms E M k) :
    SmoothForm.mapCoeff L φ ∈ exactForms 𝓘(ℝ,E) M k := by
  cases k with
  | zero =>
    have h0 : φ = 0 := h
    rw [h0,map_zero]
    exact zero_mem _
  | succ k =>
    obtain ⟨ψ,rfl⟩ := h
    rw [exactForms_succ]
    exact ⟨SmoothForm.mapCoeff L ψ,SmoothForm.mextDerivₗ_mapCoeff L ψ⟩

/-- The complex form with given real and imaginary parts. -/
def complexFormOfParts : SmoothForm 𝓘(ℝ,E) M ℝ k × SmoothForm 𝓘(ℝ,E) M ℝ k →ₗ[ℝ]
    SmoothForm 𝓘(ℝ,E) M ℂ k :=
  (SmoothForm.mapCoeff Complex.ofRealCLM).coprod
    (SmoothForm.mapCoeff ((Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ)))

theorem complexFormOfParts_re_im (φ : SmoothForm 𝓘(ℝ,E) M ℂ k) :
    complexFormOfParts (SmoothForm.mapCoeff Complex.reCLM φ,SmoothForm.mapCoeff Complex.imCLM φ) = φ := by
  apply Subtype.ext
  funext x
  ext v
  have h := Complex.re_add_im (φ.val x v)
  rw [mul_comm] at h
  simpa [complexFormOfParts] using h

theorem re_complexFormOfParts (a b : SmoothForm 𝓘(ℝ,E) M ℝ k) :
    SmoothForm.mapCoeff Complex.reCLM (complexFormOfParts (a,b)) = a := by
  apply Subtype.ext
  funext x
  ext v
  simp [complexFormOfParts]

theorem im_complexFormOfParts (a b : SmoothForm 𝓘(ℝ,E) M ℝ k) :
    SmoothForm.mapCoeff Complex.imCLM (complexFormOfParts (a,b)) = b := by
  apply Subtype.ext
  funext x
  ext v
  simp [complexFormOfParts]

theorem mextDeriv_complexFormOfParts (a b : SmoothForm 𝓘(ℝ,E) M ℝ k) :
    mextDerivₗ 𝓘(ℝ,E) k (complexFormOfParts (a,b)) =
      complexFormOfParts (mextDerivₗ 𝓘(ℝ,E) k a,mextDerivₗ 𝓘(ℝ,E) k b) := by
  simp only [complexFormOfParts,LinearMap.coprod_apply,map_add,SmoothForm.mextDerivₗ_mapCoeff]

variable (E M) in
variable (k) in
/-- The classes of the real and imaginary parts of a closed form. -/
def complexClosedParts : complexClosedForms E M k →ₗ[ℝ]
    deRhamCohomology 𝓘(ℝ,E) M k × deRhamCohomology 𝓘(ℝ,E) M k :=
  ((deRhamCohomology.mk 𝓘(ℝ,E) k).comp (complexClosedCoeff Complex.reCLM)).prod
    ((deRhamCohomology.mk 𝓘(ℝ,E) k).comp (complexClosedCoeff Complex.imCLM))

theorem surjective_complexClosedParts : Surjective (complexClosedParts E M k) := by
  rintro ⟨a,b⟩
  obtain ⟨α,rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ,E) k a
  obtain ⟨β,rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ,E) k b
  refine ⟨⟨complexFormOfParts (α.val,β.val),?_⟩,Prod.ext ?_ ?_⟩
  · change mextDerivₗ 𝓘(ℝ,E) k _ = 0
    rw [mextDeriv_complexFormOfParts,(mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp α.property,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp β.property]
    exact map_zero _
  · exact congrArg (deRhamCohomology.mk 𝓘(ℝ,E) k) (Subtype.ext (re_complexFormOfParts α.val β.val))
  · exact congrArg (deRhamCohomology.mk 𝓘(ℝ,E) k) (Subtype.ext (im_complexFormOfParts α.val β.val))

private theorem complexFormOfParts_mem_exact {a b : SmoothForm 𝓘(ℝ,E) M ℝ k} (ha : a ∈ exactForms 𝓘(ℝ,E) M k)
    (hb : b ∈ exactForms 𝓘(ℝ,E) M k) : complexFormOfParts (a,b) ∈ complexExactForms E M k := by
  cases k with
  | zero =>
    rw [exactForms_zero,Submodule.mem_bot] at ha hb
    rw [ha,hb]
    exact map_zero _
  | succ k =>
    rw [exactForms_succ] at ha hb
    obtain ⟨α,rfl⟩ := ha
    obtain ⟨β,rfl⟩ := hb
    exact ⟨complexFormOfParts (α,β),mextDeriv_complexFormOfParts α β⟩

theorem ker_complexClosedParts : LinearMap.ker (complexClosedParts E M k) =
    ((complexExactForms E M k).comap (complexClosedForms E M k).subtype).restrictScalars ℝ := by
  ext φ
  change complexClosedParts E M k φ = 0 ↔ φ.val ∈ complexExactForms E M k
  constructor
  · intro h
    have h₁ := (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) k _).mp (congrArg Prod.fst h)
    have h₂ := (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) k _).mp (congrArg Prod.snd h)
    rw [← complexFormOfParts_re_im φ.val]
    exact complexFormOfParts_mem_exact h₁ h₂
  · intro h
    exact Prod.ext ((deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) k _).mpr (mapCoeff_mem_exactForms Complex.reCLM h))
      ((deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) k _).mpr (mapCoeff_mem_exactForms Complex.imCLM h))

variable (E M) in
variable (k) in
/-- A complex de Rham class is a pair of real classes, by the real and
imaginary parts of representatives. -/
def complexDeRhamParts : ComplexDeRham E M k ≃ₗ[ℝ]
    deRhamCohomology 𝓘(ℝ,E) M k × deRhamCohomology 𝓘(ℝ,E) M k :=
  (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker_complexClosedParts.symm).trans
      ((complexClosedParts E M k).quotKerEquivOfSurjective surjective_complexClosedParts))

theorem complexDeRhamParts_mk (φ : complexClosedForms E M k) :
    complexDeRhamParts E M k (Submodule.Quotient.mk φ) =
      (deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.reCLM φ),
        deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.imCLM φ)) := rfl

end Parts

end ComplexGeometry
