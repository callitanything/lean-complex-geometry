module

public import ComplexGeometry.Manifold.Hermitian.HarmonicForms

/-!
# The Hodge decomposition of de Rham cohomology

On a complex manifold let `H^{p,q}` be the space of de Rham classes of degree `p + q` with complex
values that contain a closed form of type `(p, q)`. The definition uses neither a metric nor
coordinates. On a compact Kähler manifold the de Rham cohomology is the direct sum of these spaces,
and complex conjugation exchanges `H^{p,q}` and `H^{q,p}`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {p q k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The class of a closed form with complex values. -/
def deRhamClass (k : ℕ) : complexClosedForms E M k →ₗ[ℂ] ComplexDeRham E M k :=
  Submodule.mkQ _

/-- The closed forms of type `(p, q)`, together with zero, which has a type only if `p + q = k`. -/
def closedTypedForms (k p q : ℕ) : Submodule ℂ (complexClosedForms E M k) where
  carrier := {φ | φ.val.IsOfType J₀ p q ∨ φ = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro φ ψ (h | rfl) (h' | rfl)
    · exact Or.inl (isOfType_add h h')
    · exact Or.inl (by rwa [add_zero])
    · exact Or.inl (by rwa [zero_add])
    · exact Or.inr (add_zero _)
  smul_mem' := by
    rintro c φ (h | rfl)
    · exact Or.inl (TauCeti.SmoothForm.isOfType_iff.mpr ⟨h.add_eq, by
        have h₁ := (TauCeti.SmoothForm.isOfType_iff.mp h).2
        exact (map_smul _ c φ.val).trans
          ((congrArg (c • ·) h₁).trans (smul_comm c _ φ.val))⟩)
    · exact Or.inr (smul_zero _)

/-- **The Hodge piece `H^{p,q}`**: the classes of closed forms of type `(p, q)`. -/
def hodgePiece (k p q : ℕ) : Submodule ℂ (ComplexDeRham E M k) :=
  (closedTypedForms E M k p q).map (deRhamClass E M k)

variable {E M}

theorem mem_hodgePiece {a : ComplexDeRham E M k} (h : p + q = k) : a ∈ hodgePiece E M k p q ↔
    ∃ φ : complexClosedForms E M k, φ.val.IsOfType J₀ p q ∧ deRhamClass E M k φ = a := by
  constructor
  · rintro ⟨φ, hφ | rfl, rfl⟩
    · exact ⟨φ, hφ, rfl⟩
    · exact ⟨0, TauCeti.SmoothForm.isOfType_zero_iff.mpr h, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, Or.inl hφ, rfl⟩

theorem deRhamClass_eq_zero_iff {φ : complexClosedForms E M k} :
    deRhamClass E M k φ = 0 ↔ φ.val ∈ complexExactForms E M k :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

theorem deRhamClass_eq_iff {φ ψ : complexClosedForms E M k} :
    deRhamClass E M k φ = deRhamClass E M k ψ ↔ φ.val - ψ.val ∈ complexExactForms E M k := by
  rw [← sub_eq_zero, ← map_sub, deRhamClass_eq_zero_iff]
  rfl

/-- Typed forms with sum zero are zero, if their types are distinct. -/
theorem eq_zero_of_sum_typed {η : ℕ × ℕ → TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (ht : ∀ pq ∈ Finset.antidiagonal k, (η pq).IsOfType J₀ pq.1 pq.2)
    (h : ∑ pq ∈ Finset.antidiagonal k, η pq = 0) {pq : ℕ × ℕ} (hpq : pq ∈ Finset.antidiagonal k) :
    η pq = 0 := by
  have h₁ := congrArg ((J₀).typeProjection pq.1 pq.2) h
  rw [map_sum, map_zero, Finset.sum_eq_single pq (fun rs hrs hne ↦
    (ht rs hrs).typeProjection_of_ne hne.symm) (fun hn ↦ absurd hpq hn),
    (ht pq hpq).typeProjection_self] at h₁
  exact h₁

section Conjugation

/-- The complex conjugate of a form. -/
def conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k :=
  TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ

theorem conjForm_apply (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) (t : Fin k → E) :
    (conjForm φ).val x t = conj (φ.val x t) := by
  rw [conjForm, TauCeti.SmoothForm.coe_mapCoeff]
  exact TauCeti.RoughForm.mapCoeff_apply _ _ x t

theorem smoothForm_ext {φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : ∀ (x : M) (t : Fin k → E), φ.val x t = ψ.val x t) : φ = ψ :=
  Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext (h x))

theorem conjForm_conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : conjForm (conjForm φ) = φ :=
  smoothForm_ext fun x t ↦ by rw [conjForm_apply, conjForm_apply, Complex.conj_conj]

theorem conjForm_smul (c : ℂ) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm (c • φ) = conj c • conjForm φ :=
  smoothForm_ext fun x t ↦ by
    rw [conjForm_apply]
    refine Eq.trans (map_mul _ _ _) ?_
    exact congrArg (conj c * ·) (conjForm_apply φ x t).symm

/-- Conjugation exchanges the types `(p, q)` and `(q, p)`. -/
theorem isOfType_conjForm {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (h : φ.IsOfType J₀ p q) :
    (conjForm φ).IsOfType J₀ q p := by
  refine TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨(add_comm q p).trans h.add_eq, fun x ↦ ?_⟩
  refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨(add_comm q p).trans h.add_eq,
    ContinuousAlternatingMap.ext fun t ↦ ?_⟩
  have hx := DFunLike.congr_fun (ContinuousAlternatingMap.isOfType_iff.mp (h.apply x)).2 t
  rw [ContinuousLinearMap.alternatingDerivation_apply] at hx ⊢
  have hc := congrArg conj hx
  rw [map_sum] at hc
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ conjForm_apply φ x _) (hc.trans ?_)
  refine (map_mul _ _ _).trans ?_
  refine Eq.trans (congrArg₂ (· * ·) ?_ (conjForm_apply φ x t).symm) rfl
  rw [map_mul, map_sub, Complex.conj_natCast, Complex.conj_natCast, Complex.conj_I]
  ring

theorem complexExtDeriv_conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexExtDeriv E M k (conjForm φ) = conjForm (complexExtDeriv E M k φ) :=
  TauCeti.SmoothForm.mextDerivₗ_mapCoeff _ φ

/-- Conjugation of closed forms. -/
def conjClosed : complexClosedForms E M k →ₛₗ[starRingEnd ℂ] complexClosedForms E M k where
  toFun φ := ⟨conjForm φ.val, by
    change complexExtDeriv E M k (conjForm φ.val) = 0
    rw [complexExtDeriv_conjForm, show complexExtDeriv E M k φ.val = 0 from φ.property]
    exact map_zero (TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ))⟩
  map_add' φ ψ := Subtype.ext (map_add (TauCeti.SmoothForm.mapCoeff _) φ.val ψ.val)
  map_smul' c φ := Subtype.ext (conjForm_smul c φ.val)

theorem conjForm_mem_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : φ ∈ complexExactForms E M k) : conjForm φ ∈ complexExactForms E M k := by
  cases k with
  | zero =>
    obtain rfl : φ = 0 := h
    exact map_zero (TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  | succ k =>
    obtain ⟨α, rfl⟩ := h
    exact ⟨conjForm α, complexExtDeriv_conjForm α⟩

/-- Complex conjugation on de Rham cohomology with complex values. -/
def conjDeRham : ComplexDeRham E M k →ₛₗ[starRingEnd ℂ] ComplexDeRham E M k :=
  Submodule.mapQ _ _ conjClosed fun _ h ↦ conjForm_mem_exact h

theorem conjDeRham_class (φ : complexClosedForms E M k) :
    conjDeRham (deRhamClass E M k φ) = deRhamClass E M k (conjClosed φ) := rfl

theorem conjDeRham_conjDeRham (a : ComplexDeRham E M k) : conjDeRham (conjDeRham a) = a := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg (deRhamClass E M k) (Subtype.ext (conjForm_conjForm φ.val))

/-- **Hodge symmetry.** Conjugation maps `H^{p,q}` onto `H^{q,p}`. No metric is needed. -/
theorem conjDeRham_mem_hodgePiece {a : ComplexDeRham E M k} (h : p + q = k) :
    conjDeRham a ∈ hodgePiece E M k q p ↔ a ∈ hodgePiece E M k p q := by
  have key {p q : ℕ} (h : p + q = k) {a : ComplexDeRham E M k} (ha : a ∈ hodgePiece E M k p q) :
      conjDeRham a ∈ hodgePiece E M k q p := by
    obtain ⟨φ, hφ, rfl⟩ := (mem_hodgePiece h).mp ha
    exact (mem_hodgePiece ((add_comm q p).trans h)).mpr
      ⟨conjClosed φ, isOfType_conjForm hφ, rfl⟩
  exact ⟨fun ha ↦ conjDeRham_conjDeRham a ▸ key ((add_comm q p).trans h) ha, key h⟩

end Conjugation

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] {g : HermitianMetric E M}
  (hg : g.IsKahler)
include hg

theorem iSup_hodgePiece : ⨆ pq : Finset.antidiagonal k, hodgePiece E M k pq.val.1 pq.val.2 = ⊤ := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨η, hη, h⟩ := HermitianMetric.exists_typed_representatives e hg φ.property
  have hc (pq : Finset.antidiagonal k) : η pq.val ∈ complexClosedForms E M k :=
    g.harmonic_le_closed e (hη pq.val pq.property).1
  have hs : deRhamClass E M k φ =
      ∑ pq : Finset.antidiagonal k, deRhamClass E M k ⟨η pq.val, hc pq⟩ := by
    rw [← map_sum, deRhamClass_eq_iff, Submodule.coe_sum]
    exact (Finset.sum_coe_sort (Finset.antidiagonal k) η).symm ▸ h
  refine (show Submodule.mkQ _ φ = _ from hs) ▸ Submodule.sum_mem _ fun pq _ ↦ ?_
  exact Submodule.mem_iSup_of_mem pq
    ((mem_hodgePiece (Finset.mem_antidiagonal.mp pq.property)).mpr
      ⟨_, (hη pq.val pq.property).2, rfl⟩)

theorem iSupIndep_hodgePiece :
    iSupIndep fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2 := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine iSupIndep_of_dfinsupp_lsum_injective _ ((injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_)
  have hr (pq : ℕ × ℕ) (hpq : pq ∈ Finset.antidiagonal k) :
      ∃ η : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, ∃ h : η ∈ g.harmonic e k,
        η.IsOfType J₀ pq.1 pq.2 ∧
          deRhamClass E M k ⟨η, g.harmonic_le_closed e h⟩ = (m ⟨pq, hpq⟩).val := by
    obtain ⟨φ, hφ, h⟩ := (mem_hodgePiece (Finset.mem_antidiagonal.mp hpq)).mp (m ⟨pq, hpq⟩).property
    obtain ⟨η, hη, ht, hx⟩ := HermitianMetric.exists_harmonic_representative e hg hφ φ.property
    exact ⟨η, hη, ht, (deRhamClass_eq_iff.mpr hx).symm.trans h⟩
  choose! η hη ht hm' using hr
  have hsum : ∑ pq : Finset.antidiagonal k, (m pq).val = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum_eq_sum_fintype] at hm
    · exact hm
    · intro i
      rfl
  have hc (pq : Finset.antidiagonal k) : η pq.val ∈ complexClosedForms E M k :=
    g.harmonic_le_closed e (hη pq.val pq.property)
  have hx : ∑ pq ∈ Finset.antidiagonal k, η pq ∈ complexExactForms E M k := by
    have h : deRhamClass E M k (∑ pq : Finset.antidiagonal k, ⟨η pq.val, hc pq⟩) = 0 := by
      rw [map_sum, ← hsum]
      exact Finset.sum_congr rfl fun pq _ ↦ hm' pq.val pq.property
    rw [deRhamClass_eq_zero_iff, Submodule.coe_sum] at h
    exact (Finset.sum_coe_sort (Finset.antidiagonal k) η) ▸ h
  have hz := g.eq_zero_of_harmonic_exact e (Submodule.sum_mem _ hη) hx
  refine DFinsupp.ext fun pq ↦ Subtype.ext ?_
  refine (hm' pq.val pq.property).symm.trans ?_
  refine deRhamClass_eq_zero_iff.mpr ?_
  have h₀ := eq_zero_of_sum_typed ht hz pq.property
  change η pq.val ∈ complexExactForms E M k
  rw [h₀]
  exact Submodule.zero_mem _

/-- **The Hodge decomposition.** The complex de Rham cohomology of a compact Kähler manifold is the
direct sum of the spaces `H^{p,q}` with `p + q = k`. -/
theorem hodge_decomposition (k : ℕ) : DirectSum.IsInternal
    fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2 :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_hodgePiece hg)
    (iSup_hodgePiece hg)

end ComplexGeometry
