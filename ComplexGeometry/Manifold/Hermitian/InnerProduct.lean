module

public import ComplexGeometry.Manifold.Hermitian.Decomposition
public import ANNS.ChapterIII.SmoothL2Definite
public import ANNS.ChapterIII.FormalEnergy

/-!
# The inner product of forms and its adjoint

The `L²` inner product of forms on a compact Hermitian manifold is linear in the first argument and
conjugate-linear in the second. It is definite, so it determines the adjoint `∂̄*`. Harmonic forms
are the common kernel of `∂̄` and `∂̄*`. For type `(p, 0)` only `∂̄` occurs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q : ℕ}
  [CompactSpace M] [T2Space M]

variable (p q) in
/-- The coordinates of a form as a form of mixed type. -/
def mixedCoordinates : typedForms E M p q →ₗ[ℂ] (trivialData E M e).MixedForm ⊤ :=
  (trivialData E M e).asMixed ⊤ p q ∘ₗ (formEquiv e p q).symm.toLinearMap

omit [CompactSpace M] [T2Space M] in
theorem mixedCoordinates_injective : Function.Injective (mixedCoordinates (M := M) e p q) :=
  ((trivialData E M e).asMixed_injective ⊤ p q).comp (formEquiv e p q).symm.injective

omit [T2Space M] in
theorem l2Inner_symm (φ ψ : typedForms E M p q) :
    g.l2Inner e φ ψ = conj (g.l2Inner e ψ φ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_symm _ _ _ _

theorem l2Inner_add_left (φ φ' ψ : typedForms E M p q) :
    g.l2Inner e (φ + φ') ψ = g.l2Inner e φ ψ + g.l2Inner e φ' ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := LinearMap.map_add (mixedCoordinates e p q) φ φ'
  exact (congrArg (fun u ↦ Hodge.l2 (g.toFundamental e) (constantMetric E M e) u
    (mixedCoordinates e p q ψ)) h).trans (Hodge.l2_add _ _ _ _ (compact_mixed e _))

omit [T2Space M] in
theorem l2Inner_smul_left (c : ℂ) (φ ψ : typedForms E M p q) :
    g.l2Inner e (c • φ) ψ = c * g.l2Inner e φ ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := LinearMap.map_smul (mixedCoordinates e p q) c φ
  have h₁ : g.l2Inner e ψ (c • φ) = conj c * g.l2Inner e ψ φ :=
    (congrArg (Hodge.l2 (g.toFundamental e) (constantMetric E M e)
      (mixedCoordinates e p q ψ)) h).trans (Hodge.l2_smul_right _ _ _ _ _)
  rw [l2Inner_symm, h₁, map_mul, Complex.conj_conj, ← l2Inner_symm]

theorem l2Inner_sub_left (φ φ' ψ : typedForms E M p q) :
    g.l2Inner e (φ - φ') ψ = g.l2Inner e φ ψ - g.l2Inner e φ' ψ := by
  rw [eq_sub_iff_add_eq, ← l2Inner_add_left, sub_add_cancel]

omit [T2Space M] in
/-- The `L²` inner product of a form with itself has nonnegative real part. It is real by
`l2Inner_symm`. -/
theorem l2Inner_self_nonneg (φ : typedForms E M p q) : 0 ≤ (g.l2Inner e φ φ).re := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_nonneg _ _ _

/-- The `L²` inner product is definite. -/
theorem l2Inner_self_eq_zero {φ : typedForms E M p q} : g.l2Inner e φ φ = 0 ↔ φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  constructor
  · intro h
    have h' := Hodge.l2_definite (g.toFundamental e) (constantMetric E M e) (compact_mixed e _) h
    exact mixedCoordinates_injective e (h'.trans (LinearMap.map_zero _).symm)
  · rintro rfl
    rw [← zero_smul ℂ (0 : typedForms E M p q), l2Inner_smul_left, zero_mul]

/-- The adjoint of `∂̄` is determined by the inner product. -/
theorem delBarAdjoint_unique (ψ : typedForms E M p (q + 1)) (χ : typedForms E M p q)
    (h : ∀ φ, g.l2Inner e (typedDelBar E M p q φ) ψ = g.l2Inner e φ χ) :
    χ = g.delBarAdjoint e ψ := by
  refine sub_eq_zero.mp ((g.l2Inner_self_eq_zero e).mp ?_)
  have hz (φ) : g.l2Inner e φ χ = g.l2Inner e φ (g.delBarAdjoint e ψ) := by
    rw [← h, l2Inner_delBar]
  rw [l2Inner_sub_left, l2Inner_symm e g χ, l2Inner_symm e g (g.delBarAdjoint e ψ), hz, sub_self]

/-- A form of type `(p, 0)` is harmonic exactly when `∂̄φ = 0`. -/
theorem mem_harmonicForms_zero {φ : typedForms E M p 0} :
    φ ∈ g.harmonicForms e p 0 ↔ typedDelBar E M p 0 φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  let G := g.toFundamental e
  let h := constantMetric E M e
  let D := FormTopology.canonical (trivialData E M e)
  let v := (formEquiv e p 0).symm φ
  have hm : φ ∈ g.harmonicForms e p 0 ↔ v ∈ Hodge.harmonic G h p 0 := Submodule.mem_map_equiv _
  have hk : v ∈ Hodge.harmonic G h p 0 ↔ (trivialData E M e).dbar ⊤ p 0 v = 0 := by
    rw [Hodge.harmonic_eq G h D]
    exact (FrechetHodge.is_harmonic (Hodge.dolComplex G h D p) 0 v).trans (and_iff_left rfl)
  have h₁ : (trivialData E M e).dbar ⊤ p 0 v = 0 ↔ typedDelBar E M p 0 φ = 0 := by
    rw [← formEquiv_symm_typedDelBar]
    exact LinearEquiv.map_eq_zero_iff _
  rw [hm, hk, h₁]

/-- A form of type `(p, q + 1)` is harmonic exactly when `∂̄φ = 0` and `∂̄*φ = 0`. -/
theorem mem_harmonicForms_succ {φ : typedForms E M p (q + 1)} :
    φ ∈ g.harmonicForms e p (q + 1) ↔
      typedDelBar E M p (q + 1) φ = 0 ∧ g.delBarAdjoint e φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  let G := g.toFundamental e
  let h := constantMetric E M e
  let D := FormTopology.canonical (trivialData E M e)
  let v := (formEquiv e p (q + 1)).symm φ
  have hm : φ ∈ g.harmonicForms e p (q + 1) ↔ v ∈ Hodge.harmonic G h p (q + 1) :=
    Submodule.mem_map_equiv _
  have hk : v ∈ Hodge.harmonic G h p (q + 1) ↔ (trivialData E M e).dbar ⊤ p (q + 1) v = 0 ∧
      Hodge.dagger G h p q v = 0 := by
    rw [Hodge.harmonic_eq G h D]
    exact FrechetHodge.is_harmonic (Hodge.dolComplex G h D p) (q + 1) v
  have h₁ : (trivialData E M e).dbar ⊤ p (q + 1) v = 0 ↔ typedDelBar E M p (q + 1) φ = 0 := by
    rw [← formEquiv_symm_typedDelBar]
    exact LinearEquiv.map_eq_zero_iff _
  have h₂ : Hodge.dagger G h p q v = 0 ↔ g.delBarAdjoint e φ = 0 :=
    (LinearEquiv.map_eq_zero_iff (formEquiv e p q)).symm
  rw [hm, hk, h₁, h₂]

end ComplexGeometry.HermitianMetric
