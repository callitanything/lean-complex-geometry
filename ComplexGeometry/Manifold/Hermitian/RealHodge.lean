module

public import ComplexGeometry.Manifold.Hermitian.Hodge
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct

/-!
# Real classes of type `(p, p)`

A real de Rham class has type `(p, p)` if its complexification is in `H^{p,p}`. On a compact Kähler
manifold the real dimension of the space of these classes is the Hodge number `h^{p,p}`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open TauCeti Module Singular FormComparison
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {k p : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

variable (E M) in
/-- The complexification of a real de Rham class. -/
def complexify (k : ℕ) : deRhamCohomology 𝓘(ℝ, E) M k →ₗ[ℝ] ComplexDeRham E M k :=
  (complexDeRhamParts E M k).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _

/-- The complexification of a real class has imaginary part zero. -/
theorem complexDeRhamParts_complexify (a : deRhamCohomology 𝓘(ℝ, E) M k) :
    complexDeRhamParts E M k (complexify E M k a) = (a, 0) :=
  (complexDeRhamParts E M k).apply_symm_apply _

/-- The complexification is injective. -/
theorem complexify_injective : Function.Injective (complexify E M k) := fun a b h ↦ by
  have h' := congrArg (complexDeRhamParts E M k) h
  rw [complexDeRhamParts_complexify, complexDeRhamParts_complexify] at h'
  exact (Prod.mk.inj h').1

/-- The conjugate has the opposite imaginary part. -/
theorem complexDeRhamParts_conjDeRham (a : ComplexDeRham E M k) :
    complexDeRhamParts E M k (conjDeRham a) =
      ((complexDeRhamParts E M k a).1, -(complexDeRhamParts E M k a).2) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h₁ : complexClosedCoeff Complex.reCLM (conjClosed φ) =
      complexClosedCoeff Complex.reCLM φ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      refine (complexClosedCoeff_apply Complex.reCLM (conjClosed φ) x v).trans ?_
      refine (congrArg Complex.re (conjForm_apply φ.val x v)).trans ?_
      exact (Complex.conj_re _).trans (complexClosedCoeff_apply Complex.reCLM φ x v).symm))
  have h₂ : complexClosedCoeff Complex.imCLM (conjClosed φ) =
      -complexClosedCoeff Complex.imCLM φ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      refine (complexClosedCoeff_apply Complex.imCLM (conjClosed φ) x v).trans ?_
      refine (congrArg Complex.im (conjForm_apply φ.val x v)).trans ?_
      exact congrArg Neg.neg (complexClosedCoeff_apply Complex.imCLM φ x v).symm))
  refine (complexDeRhamParts_mk (conjClosed φ)).trans ?_
  rw [h₁, h₂]
  exact Prod.ext rfl (LinearMap.map_neg (deRhamCohomology.mk 𝓘(ℝ, E) k)
    (complexClosedCoeff Complex.imCLM φ))

variable (E M) in
/-- The real classes of type `(p, p)`. The space is zero unless `p + p = k`. -/
def realHodgePiece (k p : ℕ) : Submodule ℝ (deRhamCohomology 𝓘(ℝ, E) M k) :=
  ((hodgePiece E M k p p).restrictScalars ℝ).comap (complexify E M k)

/-- Membership is a condition on the complexification. -/
theorem mem_realHodgePiece {a : deRhamCohomology 𝓘(ℝ, E) M k} :
    a ∈ realHodgePiece E M k p ↔ complexify E M k a ∈ hodgePiece E M k p p := Iff.rfl

/-- The parts of the product of a class with `i`. -/
theorem complexDeRhamParts_I_smul (a : ComplexDeRham E M k) :
    complexDeRhamParts E M k (Complex.I • a) =
      (-(complexDeRhamParts E M k a).2, (complexDeRhamParts E M k a).1) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h₁ : complexClosedCoeff Complex.reCLM (Complex.I • φ) =
      -complexClosedCoeff Complex.imCLM φ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      refine (complexClosedCoeff_apply Complex.reCLM (Complex.I • φ) x v).trans ?_
      refine (Complex.I_mul_re (φ.val.val x v)).trans ?_
      exact congrArg Neg.neg (complexClosedCoeff_apply Complex.imCLM φ x v).symm))
  have h₂ : complexClosedCoeff Complex.imCLM (Complex.I • φ) =
      complexClosedCoeff Complex.reCLM φ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      refine (complexClosedCoeff_apply Complex.imCLM (Complex.I • φ) x v).trans ?_
      refine (Complex.I_mul_im (φ.val.val x v)).trans ?_
      exact (complexClosedCoeff_apply Complex.reCLM φ x v).symm))
  refine (complexDeRhamParts_mk (Complex.I • φ)).trans ?_
  rw [h₁, h₂]
  exact Prod.ext (LinearMap.map_neg (deRhamCohomology.mk 𝓘(ℝ, E) k)
    (complexClosedCoeff Complex.imCLM φ)) rfl

/-- The real part is half the sum of a class and its conjugate. -/
private theorem complexify_re_add_self (a : ComplexDeRham E M k) :
    complexify E M k (complexDeRhamParts E M k a).1 +
      complexify E M k (complexDeRhamParts E M k a).1 = a + conjDeRham a := by
  apply (complexDeRhamParts E M k).injective
  rw [LinearEquiv.map_add, LinearEquiv.map_add, complexDeRhamParts_complexify,
    complexDeRhamParts_conjDeRham]
  exact Prod.ext rfl ((add_zero _).trans (add_neg_cancel _).symm)

/-- The real and imaginary parts of a class of type `(p, p)` have type `(p, p)`. -/
theorem parts_mem_realHodgePiece {a : ComplexDeRham E M k}
    (ha : a ∈ hodgePiece E M k p p) :
    (complexDeRhamParts E M k a).1 ∈ realHodgePiece E M k p ∧
      (complexDeRhamParts E M k a).2 ∈ realHodgePiece E M k p := by
  have hre {b : ComplexDeRham E M k} (hb : b ∈ hodgePiece E M k p p) :
      (complexDeRhamParts E M k b).1 ∈ realHodgePiece E M k p := by
    have h₂ := Submodule.smul_mem (hodgePiece E M k p p) (2⁻¹ : ℂ)
      (Submodule.add_mem _ hb ((conjDeRham_mem_hodgePiece).mpr hb))
    rw [← complexify_re_add_self, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul] at h₂
    exact h₂
  refine ⟨hre ha, ?_⟩
  have hi := hre (Submodule.smul_mem _ Complex.I ha)
  rw [complexDeRhamParts_I_smul] at hi
  exact neg_mem_iff.mp hi

/-- The class `a + i b` has real part `a` and imaginary part `b`. -/
theorem complexDeRhamParts_ofParts (a b : deRhamCohomology 𝓘(ℝ, E) M k) :
    complexDeRhamParts E M k (complexify E M k a + Complex.I • complexify E M k b) = (a, b) := by
  rw [LinearEquiv.map_add, complexDeRhamParts_I_smul, complexDeRhamParts_complexify,
    complexDeRhamParts_complexify]
  simp

/-- A form of type `(1, 1)` is invariant under multiplication by `i`. -/
theorem apply_smul_I_of_isOfType {φ : SmoothForm 𝓘(ℝ, E) M ℂ 2} (h : φ.IsOfType J₀ 1 1)
    (x : M) (v w : E) :
    φ.val x ![(Complex.I • v : E), (Complex.I • w : E)] = φ.val x ![v, w] := by
  let F : E [⋀^Fin 2]→L[ℝ] ℂ := φ.val x
  have hd (a b : E) : F ![(Complex.I • a : E), b] + F ![a, (Complex.I • b : E)] = 0 := by
    have hx := DFunLike.congr_fun (ContinuousAlternatingMap.isOfType_iff.mp (h.apply x)).2 ![a, b]
    rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two] at hx
    have h₀ : Function.update ![a, b] 0 ((J₀).toEndomorphism x a) = ![(Complex.I • a : E), b] := by
      funext i
      fin_cases i
      · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x a
      · rfl
    have h₁ : Function.update ![a, b] 1 ((J₀).toEndomorphism x b) = ![a, (Complex.I • b : E)] := by
      funext i
      fin_cases i
      · rfl
      · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x b
    refine (congrArg₂ (fun u w ↦ F u + F w) h₀ h₁).symm.trans (hx.trans ?_)
    rw [sub_self, zero_mul, zero_smul]
    rfl
  have h₁ := hd v (Complex.I • w)
  have h₂ : F ![v, (Complex.I • Complex.I • w : E)] = -F ![v, w] := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hu (c : E) : Function.update ![v, w] 1 c = ![v, c] := by
      funext i
      fin_cases i <;> rfl
    have h₃ := F.map_update_smul ![v, w] 1 (-1 : ℝ) w
    rw [hu, hu, neg_one_smul, neg_one_smul] at h₃
    exact h₃
  rw [h₂] at h₁
  exact sub_eq_zero.mp ((sub_eq_add_neg _ _).trans h₁)

/-- The complexification of the class of a real form. -/
theorem complexify_mk (σ : closedForms 𝓘(ℝ, E) M k) (φ : complexClosedForms E M k)
    (h : φ.val = SmoothForm.mapCoeff Complex.ofRealCLM σ.val) :
    complexify E M k (deRhamCohomology.mk 𝓘(ℝ, E) k σ) = deRhamClass E M k φ := by
  apply (complexDeRhamParts E M k).injective
  rw [complexDeRhamParts_complexify]
  refine Eq.symm ((complexDeRhamParts_mk φ).trans ?_)
  have hv (x : M) (v : Fin k → E) : φ.val.val x v = (σ.val.val x v : ℂ) := by
    rw [h, SmoothForm.coe_mapCoeff]
    exact RoughForm.mapCoeff_apply _ _ x v
  have h₁ : complexClosedCoeff Complex.reCLM φ = σ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
      (complexClosedCoeff_apply _ φ x v).trans ((congrArg Complex.re (hv x v)).trans
        (Complex.ofReal_re _))))
  have h₂ : complexClosedCoeff Complex.imCLM φ = 0 :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
      (complexClosedCoeff_apply _ φ x v).trans ((congrArg Complex.im (hv x v)).trans
        (Complex.ofReal_im _))))
  rw [h₁, h₂, LinearMap.map_zero]

/-- The complexification is multiplicative. -/
theorem complexify_product [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℂ E] {k l : ℕ}
    (a : deRhamCohomology 𝓘(ℝ, E) M k) (b : deRhamCohomology 𝓘(ℝ, E) M l) :
    complexDeRhamProduct E M k l (complexify E M k a) (complexify E M l b) =
      complexify E M (k + l) (deRhamProduct 𝓘(ℝ, E) M k l a b) := by
  apply (complexDeRhamParts E M (k + l)).injective
  rw [complexDeRhamParts_product, complexDeRhamParts_complexify, complexDeRhamParts_complexify,
    complexDeRhamParts_complexify]
  refine Prod.ext ?_ ?_
  · simp
  · simp

variable [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] {g : HermitianMetric E M}

/-- The real and imaginary parts identify `H^{p,p}` with pairs of real classes of type `(p, p)`. -/
private def realPartsEquiv :
    (hodgePiece E M k p p).restrictScalars ℝ ≃ₗ[ℝ]
      realHodgePiece E M k p × realHodgePiece E M k p :=
  { toFun := fun a ↦ (⟨_, (parts_mem_realHodgePiece a.property).1⟩,
      ⟨_, (parts_mem_realHodgePiece a.property).2⟩)
    map_add' := fun a b ↦ Prod.ext
      (Subtype.ext (congrArg Prod.fst
        (LinearEquiv.map_add (complexDeRhamParts E M k) a.val b.val)))
      (Subtype.ext (congrArg Prod.snd
        (LinearEquiv.map_add (complexDeRhamParts E M k) a.val b.val)))
    map_smul' := fun c a ↦ Prod.ext
      (Subtype.ext (congrArg Prod.fst (LinearEquiv.map_smul (complexDeRhamParts E M k) c a.val)))
      (Subtype.ext (congrArg Prod.snd (LinearEquiv.map_smul (complexDeRhamParts E M k) c a.val)))
    invFun := fun w ↦ ⟨complexify E M k w.1.val + Complex.I • complexify E M k w.2.val,
      Submodule.add_mem (hodgePiece E M k p p) w.1.property
        (Submodule.smul_mem (hodgePiece E M k p p) Complex.I w.2.property)⟩
    left_inv := fun _ ↦ Subtype.ext ((complexDeRhamParts E M k).injective
      (complexDeRhamParts_ofParts _ _))
    right_inv := fun w ↦ Prod.ext
      (Subtype.ext (congrArg Prod.fst (complexDeRhamParts_ofParts w.1.val w.2.val)))
      (Subtype.ext (congrArg Prod.snd (complexDeRhamParts_ofParts w.1.val w.2.val))) }

/-- On a compact Hausdorff complex manifold the space of real classes of type `(p, p)` is
finite-dimensional. -/
theorem finite_realHodgePiece (k p : ℕ) : Module.Finite ℝ (realHodgePiece E M k p) := by
  have := finite_complexDeRham E M k
  have : Module.Finite ℝ (ComplexDeRham E M k) := Module.Finite.trans ℂ _
  have : Module.Finite ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k × TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.equiv (complexDeRhamParts E M k)
  have : Module.Finite ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k))
      Prod.fst_surjective
  infer_instance

/-- On a compact Kähler manifold the space of real classes of type `(p, p)` has dimension
`h^{p,p}`. -/
theorem finrank_realHodgePiece (hK : ∃ g : HermitianMetric E M, g.IsKahler) (h : p + p = k) :
    finrank ℝ (realHodgePiece E M k p) = hodgeNumber E M p p := by
  have := finite_realHodgePiece (E := E) (M := M) k p
  have h₂ : finrank ℝ ((hodgePiece E M k p p).restrictScalars ℝ) =
      2 * finrank ℂ (hodgePiece E M k p p) := finrank_real_of_complex (hodgePiece E M k p p)
  have h₃ := (realPartsEquiv (E := E) (M := M) (k := k) (p := p)).finrank_eq
  rw [h₂, finrank_hodgePiece hK h, finrank_prod] at h₃
  omega

end ComplexGeometry
