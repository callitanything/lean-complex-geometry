module

public import ComplexGeometry.Manifold.Hermitian.Dolbeault
import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.Sheaf.HolomorphicForm.DegreeZero
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Hermitian.Bundle

/-! # Hodge decomposition and Hodge numbers

On a compact Hausdorff Kähler manifold, Hodge pieces are isomorphic to cohomology of holomorphic
forms. Their dimensions satisfy Hodge symmetry and determine the Betti numbers.

The current Hodge API takes both the model space and the manifold in `Type`. Its comparisons
with sheaf cohomology use the current universe-zero sheaf and cohomology constructions. -/

public section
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
@[expose] def deRhamClass (k : ℕ) : complexClosedForms E M k →ₗ[ℂ] ComplexDeRham E M k :=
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

/-- **The Hodge piece `H^{p,q}`**: the classes of closed forms of type `(p, q)`.
It is zero when `p + q ≠ k`. -/
def hodgePiece (k p q : ℕ) : Submodule ℂ (ComplexDeRham E M k) :=
  (closedTypedForms E M k p q).map (deRhamClass E M k)

variable {E M}

/-- A class lies in the Hodge piece exactly when it has a closed representative of that type. -/
theorem mem_hodgePiece {a : ComplexDeRham E M k} (h : p + q = k) : a ∈ hodgePiece E M k p q ↔
    ∃ φ : complexClosedForms E M k, φ.val.IsOfType J₀ p q ∧ deRhamClass E M k φ = a := by
  constructor
  · rintro ⟨φ, hφ | rfl, rfl⟩
    · exact ⟨φ, hφ, rfl⟩
    · exact ⟨0, TauCeti.SmoothForm.isOfType_zero_iff.mpr h, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, Or.inl hφ, rfl⟩

/-- A Hodge piece is zero when its bidegree does not add to the total degree. -/
theorem hodgePiece_eq_bot_of_ne (h : p + q ≠ k) : hodgePiece E M k p q = ⊥ := by
  apply le_antisymm
  · intro a ha
    obtain ⟨φ, hφ | hφ, rfl⟩ := ha
    · exact (h hφ.add_eq).elim
    · subst φ
      simp
  · exact bot_le

/-- A closed form represents zero in complex de Rham cohomology exactly when it is exact. -/
theorem deRhamClass_eq_zero_iff {φ : complexClosedForms E M k} :
    deRhamClass E M k φ = 0 ↔ φ.val ∈ complexExactForms E M k :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/-- Two closed forms represent the same de Rham class exactly when their difference is exact. -/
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
@[expose] def conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k :=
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
@[expose] def conjClosed : complexClosedForms E M k →ₛₗ[starRingEnd ℂ] complexClosedForms E M k where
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
@[expose] def conjDeRham : ComplexDeRham E M k →ₛₗ[starRingEnd ℂ] ComplexDeRham E M k :=
  Submodule.mapQ _ _ conjClosed fun _ h ↦ conjForm_mem_exact h

/-- Conjugation of a de Rham class is represented by the conjugate of a closed form. -/
theorem conjDeRham_class (φ : complexClosedForms E M k) :
    conjDeRham (deRhamClass E M k φ) = deRhamClass E M k (conjClosed φ) := rfl

/-- Complex conjugation is an involution on complex de Rham cohomology. -/
theorem conjDeRham_conjDeRham (a : ComplexDeRham E M k) : conjDeRham (conjDeRham a) = a := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg (deRhamClass E M k) (Subtype.ext (conjForm_conjForm φ.val))

/-- **Hodge symmetry.** Conjugation maps `H^{p,q}` onto `H^{q,p}`. No metric is needed. -/
theorem conjDeRham_mem_hodgePiece {a : ComplexDeRham E M k} :
    conjDeRham a ∈ hodgePiece E M k q p ↔ a ∈ hodgePiece E M k p q := by
  have key {p q : ℕ} {a : ComplexDeRham E M k} (ha : a ∈ hodgePiece E M k p q) :
      conjDeRham a ∈ hodgePiece E M k q p := by
    obtain ⟨φ, hφ, rfl⟩ := ha
    change φ.val.IsOfType J₀ p q ∨ φ = 0 at hφ
    rcases hφ with hφ | rfl
    · exact ⟨conjClosed φ, Or.inl (isOfType_conjForm hφ), (conjDeRham_class φ).symm⟩
    · simp
  exact ⟨fun ha ↦ conjDeRham_conjDeRham a ▸ key ha, key⟩

end Conjugation

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] {g : HermitianMetric E M}
  (hg : g.IsKahler)
include hg

private theorem iSup_hodgePiece : ⨆ pq : Finset.antidiagonal k, hodgePiece E M k pq.val.1 pq.val.2 = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨η, hη, h⟩ := HermitianMetric.exists_typed_representatives hg φ.property
  have hc (pq : Finset.antidiagonal k) : η pq.val ∈ complexClosedForms E M k :=
    g.harmonic_le_closed (hη pq.val pq.property).1
  have hs : deRhamClass E M k φ =
      ∑ pq : Finset.antidiagonal k, deRhamClass E M k ⟨η pq.val, hc pq⟩ := by
    rw [← map_sum, deRhamClass_eq_iff, Submodule.coe_sum]
    exact (Finset.sum_coe_sort (Finset.antidiagonal k) η).symm ▸ h
  refine (show Submodule.mkQ _ φ = _ from hs) ▸ Submodule.sum_mem _ fun pq _ ↦ ?_
  exact Submodule.mem_iSup_of_mem pq
    ((mem_hodgePiece (Finset.mem_antidiagonal.mp pq.property)).mpr
      ⟨_, (hη pq.val pq.property).2, rfl⟩)

private theorem iSupIndep_hodgePiece :
    iSupIndep fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2 := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ((injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_)
  have hr (pq : ℕ × ℕ) (hpq : pq ∈ Finset.antidiagonal k) :
      ∃ η : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, ∃ h : η ∈ g.harmonic k,
        η.IsOfType J₀ pq.1 pq.2 ∧
          deRhamClass E M k ⟨η, g.harmonic_le_closed h⟩ = (m ⟨pq, hpq⟩).val := by
    obtain ⟨φ, hφ, h⟩ := (mem_hodgePiece (Finset.mem_antidiagonal.mp hpq)).mp (m ⟨pq, hpq⟩).property
    obtain ⟨η, hη, ht, hx⟩ := HermitianMetric.exists_harmonic_representative hg hφ φ.property
    exact ⟨η, hη, ht, (deRhamClass_eq_iff.mpr hx).symm.trans h⟩
  choose! η hη ht hm' using hr
  have hsum : ∑ pq : Finset.antidiagonal k, (m pq).val = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum_eq_sum_fintype] at hm
    · exact hm
    · intro i
      rfl
  have hc (pq : Finset.antidiagonal k) : η pq.val ∈ complexClosedForms E M k :=
    g.harmonic_le_closed (hη pq.val pq.property)
  have hx : ∑ pq ∈ Finset.antidiagonal k, η pq ∈ complexExactForms E M k := by
    have h : deRhamClass E M k (∑ pq : Finset.antidiagonal k, ⟨η pq.val, hc pq⟩) = 0 := by
      rw [map_sum, ← hsum]
      exact Finset.sum_congr rfl fun pq _ ↦ hm' pq.val pq.property
    rw [deRhamClass_eq_zero_iff, Submodule.coe_sum] at h
    exact (Finset.sum_coe_sort (Finset.antidiagonal k) η) ▸ h
  have hz := g.eq_zero_of_harmonic_exact (Submodule.sum_mem _ hη) hx
  refine DFinsupp.ext fun pq ↦ Subtype.ext ?_
  refine (hm' pq.val pq.property).symm.trans ?_
  refine deRhamClass_eq_zero_iff.mpr ?_
  have h₀ := eq_zero_of_sum_typed ht hz pq.property
  change η pq.val ∈ complexExactForms E M k
  rw [h₀]
  exact Submodule.zero_mem _

omit hg in
/-- **The Hodge decomposition.** The complex de Rham cohomology of a compact Hausdorff Kähler
manifold is the direct sum of the spaces `H^{p,q}` with `p + q = k`. -/
theorem hodge_decomposition (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ) :
    DirectSum.IsInternal fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2 := by
  let hg := Classical.choose_spec hK
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_hodgePiece hg)
    (iSup_hodgePiece hg)

end ComplexGeometry

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open FormComparison ANNSComparison HermitianMetric
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
  {g : HermitianMetric E M} {p q : ℕ}

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
/-- The class of a closed form of type `(p, q)` belongs to the corresponding Hodge piece. -/
theorem class_mem_hodgePiece (φ : typedForms E M p q)
    (hc : φ.val ∈ complexClosedForms E M (p + q)) :
    deRhamClass E M (p + q) ⟨φ.val, hc⟩ ∈ hodgePiece E M (p + q) p q := by
  have hφ : φ.val.IsOfType J₀ p q := φ.property
  exact (mem_hodgePiece rfl).mpr ⟨⟨φ.val, hc⟩, hφ, rfl⟩

namespace HermitianMetric

variable (hg : g.IsKahler)
include hg

/-- A closed form of type `(p, q)` differs from a harmonic form of the same type by a form which is
exact for `d` and for `∂̄`. -/
theorem exists_common_representative (φ : typedForms E M p q)
    (hc : φ.val ∈ complexClosedForms E M (p + q)) : ∃ η ∈ g.harmonicForms p q,
      φ.val - η.val ∈ complexExactForms E M (p + q) ∧ φ - η ∈ delBarRange E M p q := by
  have hb := typedDelBar_of_closed hc
  cases q with
  | zero =>
    exact ⟨φ, (g.mem_harmonicForms_zero).mpr hb, by rw [sub_self]; exact Submodule.zero_mem _,
      by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ q =>
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian φ
    let u := typedDelBar E M p q (g.delBarAdjoint ψ)
    let w := g.delBarAdjoint (typedDelBar E M p (q + 1) ψ)
    have hw : typedDelBar E M p (q + 1) w = 0 := by
      have h₁ := congrArg (typedDelBar E M p (q + 1)) h
      rw [LinearMap.map_add, LinearMap.map_add, hb, g.typedDelBar_of_harmonic hη,
        typedDelBar_typedDelBar, zero_add, zero_add] at h₁
      exact h₁.symm
    have hw₀ : w = 0 := by
      refine (g.l2Inner_self_eq_zero).mp ?_
      refine (g.l2Inner_delBar w (typedDelBar E M p (q + 1) ψ)).symm.trans ?_
      rw [hw, ← formInner_typed]
      exact g.formInner_zero_left _
    have hs : φ = η + u := by
      refine h.trans (congrArg (η + ·) ?_)
      change u + w = u
      rw [hw₀, add_zero]
    refine ⟨η, hη, ?_, ⟨g.delBarAdjoint ψ, ?_⟩⟩
    · have hl := typed_laplacian hg ψ
      have hd : φ.val = η.val +
          (complexExtDeriv E M (p + q) ((1 / 2 : ℂ) • g.extDerivStar ψ.val) +
            g.extDerivStar ((1 / 2 : ℂ) • complexExtDeriv E M (p + q + 1) ψ.val)) := by
        refine (congrArg Subtype.val h).trans (congrArg (η.val + ·) (hl.trans ?_))
        rw [LinearMap.map_smul, LinearMap.map_smul, smul_add]
        rfl
      have hx := closed_decomposition (k := p + q) (φ := φ.val) (η := η.val) hc
        (g.harmonic_le_closed (typed_mem_harmonic hg hη)) hd
      exact ⟨_, (sub_eq_of_eq_add' hx).symm⟩
    · exact (sub_eq_of_eq_add' hs).symm

/-- The map from harmonic forms of type `(p, q)` to `H^{p,q}`. -/
private def harmonicToPiece : g.harmonicForms p q →ₗ[ℂ] hodgePiece E M (p + q) p q where
  toFun η := ⟨_, class_mem_hodgePiece η.val
    (g.harmonic_le_closed (typed_mem_harmonic hg η.property))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem harmonicToPiece_bijective :
    Function.Bijective (harmonicToPiece hg (p := p) (q := q)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun η h ↦ ?_, fun a ↦ ?_⟩
  · have h₁ := deRhamClass_eq_zero_iff.mp (congrArg Subtype.val h)
    exact Subtype.ext (Subtype.ext
      (g.eq_zero_of_harmonic_exact (typed_mem_harmonic hg η.property) h₁))
  · obtain ⟨φ, hφ, h⟩ := (mem_hodgePiece rfl).mp a.property
    obtain ⟨η, hη, hx, -⟩ := exists_common_representative hg ⟨φ.val, hφ⟩ φ.property
    exact ⟨⟨η, hη⟩, Subtype.ext ((deRhamClass_eq_iff.mpr hx).symm.trans h)⟩

end HermitianMetric

variable (g) in
/-- The Dolbeault class of a harmonic form. -/
private def harmonicToCohomology : g.harmonicForms p q →ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  typedDolbeaultClass E M p q ∘ₗ (g.harmonicForms p q).subtype.codRestrict _ fun η ↦
    g.typedDelBar_of_harmonic η.property

private theorem harmonicToCohomology_bijective :
    Function.Bijective (harmonicToCohomology g (p := p) (q := q)) := by
  let F := Hodge.harmonicIso g.toFundamental (constantMetric E M) p q ≪≫ₗ
    scalarDolbeaultEquiv E M 𝐞 p q
  let N : g.harmonicForms p q ≃
      Hodge.harmonic g.toFundamental (constantMetric E M) p q :=
    { toFun := fun η ↦
        ⟨(formEquiv 𝐞 p q).symm η.val, (g.mem_harmonicForms_iff η.val).mp η.property⟩
      invFun := fun v ↦ ⟨formEquiv 𝐞 p q v.val, ⟨v.val, v.property, rfl⟩⟩
      left_inv := fun η ↦ Subtype.ext ((formEquiv 𝐞 p q).apply_symm_apply η.val)
      right_inv := fun v ↦ Subtype.ext ((formEquiv 𝐞 p q).symm_apply_apply v.val) }
  exact (N.trans F.toEquiv).bijective

/-- On a compact Hausdorff complex manifold, a Hermitian metric identifies harmonic
forms of type `(p,q)` with the cohomology of holomorphic `p`-forms. No Kähler
condition is needed. The trivial line is equipped with its constant metric. -/
def HermitianMetric.harmonicDolbeaultEquiv (g : HermitianMetric E M) (p q : ℕ) :
    g.harmonicForms p q ≃ₗ[ℂ] moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  LinearEquiv.ofBijective _ (harmonicToCohomology_bijective (g := g) (p := p) (q := q))

/-- The harmonic representative maps to its Dolbeault class. -/
theorem HermitianMetric.harmonicDolbeaultEquiv_apply (g : HermitianMetric E M) (p q : ℕ)
    (η : g.harmonicForms p q) :
    g.harmonicDolbeaultEquiv p q η =
      typedDolbeaultClass E M p q ⟨η.val, g.typedDelBar_of_harmonic η.property⟩ := by
  unfold HermitianMetric.harmonicDolbeaultEquiv harmonicToCohomology
  rfl

/-- Every Dolbeault cohomology class has exactly one harmonic representative for the
chosen Hermitian metric. -/
theorem HermitianMetric.existsUnique_harmonicDolbeault (g : HermitianMetric E M) (p q : ℕ)
    (u : moduleCohomology (HolomorphicForm.moduleSheaf E M p) q) :
    ∃! η : g.harmonicForms p q,
      typedDolbeaultClass E M p q ⟨η.val, g.typedDelBar_of_harmonic η.property⟩ = u := by
  simpa only [← HermitianMetric.harmonicDolbeaultEquiv_apply] using
    (g.harmonicDolbeaultEquiv p q).bijective.existsUnique u

variable (hK : ∃ g : HermitianMetric E M, g.IsKahler)

/-- **Hodge pieces and holomorphic forms.** On a compact Hausdorff Kähler manifold `H^{p,q}` is isomorphic to
`H^q(X, Ω^p)`. The model space and the manifold are in `Type`. The target uses the universe-zero
sheaf of holomorphic forms and module cohomology. -/
def hodgePieceEquiv : hodgePiece E M (p + q) p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  (LinearEquiv.ofBijective _ (harmonicToPiece_bijective (Classical.choose_spec hK))).symm ≪≫ₗ
    (Classical.choose hK).harmonicDolbeaultEquiv p q

/-- On a compact Hausdorff Kähler manifold, the isomorphism sends the class of a closed form of
type `(p, q)` to its Dolbeault class. It is therefore independent of the metric. -/
theorem hodgePieceEquiv_class (φ : typedForms E M p q)
    (hc : φ.val ∈ complexClosedForms E M (p + q)) :
    hodgePieceEquiv hK ⟨_, class_mem_hodgePiece φ hc⟩ =
      typedDolbeaultClass E M p q ⟨φ, typedDelBar_of_closed hc⟩ := by
  let hg := Classical.choose_spec hK
  obtain ⟨η, hη, hx, hy⟩ := exists_common_representative hg φ hc
  have h : LinearEquiv.ofBijective _ (harmonicToPiece_bijective hg) ⟨η, hη⟩ =
      (⟨_, class_mem_hodgePiece φ hc⟩ : hodgePiece E M (p + q) p q) :=
    Subtype.ext (deRhamClass_eq_iff.mpr hx).symm
  rw [← h, hodgePieceEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (typedDolbeaultClass_eq hy).symm

end ComplexGeometry

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open FormComparison ANNSComparison HermitianMetric Module
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- The Hodge number `h^{p,q} = dim H^q(X, Ω^p)`. As `finrank` is used, this is zero when the
cohomology is infinite-dimensional. See `Module.finrank_of_infinite_dimensional`. -/
@[expose] def hodgeNumber (p q : ℕ) : ℕ :=
  finrank ℂ (moduleCohomology (HolomorphicForm.moduleSheaf E M p) q)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
/-- The Hodge number `h^{0,q}` is the dimension of the cohomology of the structure sheaf. -/
theorem hodgeNumber_zero_left (q : ℕ) :
    hodgeNumber E M 0 q = finrank ℂ (holomorphicCohomology E M q) :=
  (moduleCohomologyEquiv (q := q) (HolomorphicForm.zeroIso E M)).finrank_eq.symm

/-- Complex de Rham cohomology is finite-dimensional on every compact Hausdorff complex manifold. -/
theorem finite_complexDeRham (k : ℕ) : Module.Finite ℂ (ComplexDeRham E M k) := by
  have h : Cardinal.toENat (Module.rank ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k)) ≠ ⊤ := by
    rw [← bettiNumber_eq_rank_deRhamCohomology E M k,
      bettiNumber_eq_finrank_rationalCohomology_compact E M k]
    exact ENat.natCast_ne_top _
  have : Module.Finite ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_ne_top.mp h)
  have : Module.Finite ℝ (ComplexDeRham E M k) :=
    Module.Finite.equiv (complexDeRhamParts E M k).symm
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

/-- Every Hodge piece is finite-dimensional on a compact Hausdorff complex manifold. -/
theorem finite_hodgePiece (k p q : ℕ) : Module.Finite ℂ (hodgePiece E M k p q) := by
  have := finite_complexDeRham E M k
  infer_instance

variable {E M}

/-- On a compact Hausdorff Kähler manifold, if `p + q = k`, the dimension of the Hodge piece of
total degree `k` and bidegree `(p, q)` is its Hodge number. -/
theorem finrank_hodgePiece (hK : ∃ g : HermitianMetric E M, g.IsKahler) {k p q : ℕ} (h : p + q = k) :
    finrank ℂ (hodgePiece E M k p q) = hodgeNumber E M p q := by
  subst h
  exact (hodgePieceEquiv hK).finrank_eq

/-- **Symmetry of Hodge numbers** on a compact Hausdorff Kähler manifold. -/
theorem hodgeNumber_symm (hK : ∃ g : HermitianMetric E M, g.IsKahler) (p q : ℕ) : hodgeNumber E M p q = hodgeNumber E M q p := by
  rw [← finrank_hodgePiece hK rfl, ← finrank_hodgePiece hK (add_comm q p)]
  let c : hodgePiece E M (p + q) p q ≃+ hodgePiece E M (p + q) q p :=
    { toFun := fun a ↦ ⟨conjDeRham a.val, (conjDeRham_mem_hodgePiece).mpr a.property⟩
      invFun := fun a ↦
        ⟨conjDeRham a.val, (conjDeRham_mem_hodgePiece).mpr a.property⟩
      left_inv := fun a ↦ Subtype.ext (conjDeRham_conjDeRham a.val)
      right_inv := fun a ↦ Subtype.ext (conjDeRham_conjDeRham a.val)
      map_add' := fun a b ↦ Subtype.ext (map_add conjDeRham a.val b.val) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) c
    (starRingAut (R := ℂ)).bijective fun r a ↦ Subtype.ext (conjDeRham.map_smulₛₗ r a.val))

/-- The Hodge decomposition as a linear equivalence on a compact Hausdorff Kähler manifold. -/
@[expose] def hodgeEquiv (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ) :
    DirectSum (Finset.antidiagonal k) (fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2) ≃ₗ[ℂ]
      ComplexDeRham E M k :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap
    fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2)
    (hodge_decomposition hK k)

/-- On a compact Hausdorff Kähler manifold, the Hodge decomposition map is the sum of the
inclusions of its pieces. -/
theorem hodgeEquiv_apply (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ)
    (a : DirectSum (Finset.antidiagonal k)
      (fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2)) :
    hodgeEquiv hK k a = (DirectSum.coeLinearMap
      fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2) a := rfl

/-- On a compact Hausdorff Kähler manifold, **the dimension of de Rham cohomology** is the sum
of the Hodge numbers. -/
theorem finrank_complexDeRham (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ) : finrank ℂ (ComplexDeRham E M k) =
    ∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 := by
  classical
  have hf (pq : Finset.antidiagonal k) : Module.Finite ℂ (hodgePiece E M k pq.val.1 pq.val.2) :=
    finite_hodgePiece E M k pq.val.1 pq.val.2
  rw [← (hodgeEquiv hK k).finrank_eq, finrank_directSum,
    ← Finset.sum_coe_sort (Finset.antidiagonal k) fun pq ↦ hodgeNumber E M pq.1 pq.2]
  exact Finset.sum_congr rfl fun pq _ ↦
    finrank_hodgePiece hK (Finset.mem_antidiagonal.mp pq.property)

/-- On a compact Hausdorff complex manifold the dimension of complex de Rham cohomology is the rank of integral
homology. -/
theorem finrank_complexDeRham_eq_finrank_integralHomology (k : ℕ) :
    finrank ℂ (ComplexDeRham E M k) = finrank ℤ (IntegralHomology M k) := by
  have := finite_complexDeRham E M k
  have hR : Module.Finite ℝ (ComplexDeRham E M k) := Module.Finite.trans ℂ _
  let P := complexDeRhamParts E M k
  have hP : Module.Finite ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k × TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.equiv P
  have hD : Module.Finite ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k))
      Prod.fst_surjective
  have h := P.finrank_eq
  rw [finrank_prod, finrank_real_of_complex, ← two_mul] at h
  rw [← finrank_deRhamCohomology E M k]
  omega

/-- On a compact Hausdorff Kähler manifold, the rank of integral homology of degree `k` is the sum
of the Hodge numbers `h^{p,q}` with `p + q = k`. -/
theorem finrank_integralHomology_eq_sum_hodgeNumber (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ) : finrank ℤ (IntegralHomology M k) =
    ∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 := by
  rw [← finrank_complexDeRham_eq_finrank_integralHomology (E := E) (M := M), finrank_complexDeRham hK]

/-- **Betti numbers and Hodge numbers.** On a compact Hausdorff Kähler manifold, the Betti number
of degree `k` is the sum of the Hodge numbers `h^{p,q}` with `p + q = k`. -/
theorem bettiNumber_eq_sum_hodgeNumber (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ) : bettiNumber M k =
    ((∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 : ℕ) : ℕ∞) := by
  have h : bettiNumber M k ≠ ⊤ := by
    rw [bettiNumber_eq_finrank_rationalCohomology_compact E M k]
    exact ENat.natCast_ne_top _
  rw [← finrank_integralHomology_eq_sum_hodgeNumber hK, ← bettiNumber_toNat, ENat.natCast_toNat h]

/-- On a compact Hausdorff Kähler manifold the first Betti number is twice the irregularity. -/
theorem firstBettiNumber_eq_twice_irregularity (hK : ∃ g : HermitianMetric E M, g.IsKahler) : firstBettiNumber M =
    ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) := by
  rw [firstBettiNumber, bettiNumber_eq_sum_hodgeNumber hK,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide),
    hodgeNumber_symm hK 1 0, hodgeNumber_zero_left, two_mul]

/-- **Odd Betti numbers of a compact Hausdorff Kähler manifold are even.** -/
theorem even_finrank_integralHomology (hK : ∃ g : HermitianMetric E M, g.IsKahler) {k : ℕ} (hk : Odd k) :
    Even (finrank ℤ (IntegralHomology M k)) := by
  rw [finrank_integralHomology_eq_sum_hodgeNumber hK, ← ZMod.natCast_eq_zero_iff_even,
    Nat.cast_sum]
  refine Finset.sum_involution (fun pq _ ↦ pq.swap) (fun pq _ ↦ ?_) (fun pq hpq _ h ↦ ?_)
    (fun pq hpq ↦ Finset.mem_antidiagonal.mpr
      ((add_comm pq.2 pq.1).trans (Finset.mem_antidiagonal.mp hpq))) (fun pq _ ↦ pq.swap_swap)
  · rw [Prod.fst_swap, Prod.snd_swap, hodgeNumber_symm hK pq.2 pq.1]
    exact CharTwo.add_self_eq_zero _
  · have h₁ : pq.2 = pq.1 := congrArg Prod.fst h
    have h₂ := Finset.mem_antidiagonal.mp hpq
    obtain ⟨m, rfl⟩ := hk
    omega

end ComplexGeometry
