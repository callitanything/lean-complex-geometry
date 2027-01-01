module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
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
  (g : HermitianMetric E M) {p q : ℕ}
  [CompactSpace M] [T2Space M]

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

variable (p q) in
/-- The coordinates of a form as a form of mixed type. -/
def mixedCoordinates : typedForms E M p q →ₗ[ℂ] (trivialData E M 𝐞).MixedForm ⊤ :=
  (trivialData E M 𝐞).asMixed ⊤ p q ∘ₗ (formEquiv 𝐞 p q).symm.toLinearMap

omit [CompactSpace M] [T2Space M] in
theorem mixedCoordinates_injective : Function.Injective (mixedCoordinates (E := E) (M := M) p q) :=
  ((trivialData E M 𝐞).asMixed_injective ⊤ p q).comp (formEquiv 𝐞 p q).symm.injective

omit [T2Space M] in
theorem l2Inner_symm (φ ψ : typedForms E M p q) :
    g.l2Inner φ ψ = conj (g.l2Inner ψ φ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_symm _ _ _ _

theorem l2Inner_add_left (φ φ' ψ : typedForms E M p q) :
    g.l2Inner (φ + φ') ψ = g.l2Inner φ ψ + g.l2Inner φ' ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := LinearMap.map_add (mixedCoordinates p q) φ φ'
  exact (congrArg (fun u ↦ Hodge.l2 g.toFundamental (constantMetric E M) u
    (mixedCoordinates p q ψ)) h).trans (Hodge.l2_add _ _ _ _ (compact_mixed _))

omit [T2Space M] in
theorem l2Inner_smul_left (c : ℂ) (φ ψ : typedForms E M p q) :
    g.l2Inner (c • φ) ψ = c * g.l2Inner φ ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := LinearMap.map_smul (mixedCoordinates p q) c φ
  have h₁ : g.l2Inner ψ (c • φ) = conj c * g.l2Inner ψ φ :=
    (congrArg (Hodge.l2 g.toFundamental (constantMetric E M)
      (mixedCoordinates p q ψ)) h).trans (Hodge.l2_smul_right _ _ _ _ _)
  rw [l2Inner_symm, h₁, map_mul, Complex.conj_conj, ← l2Inner_symm]

theorem l2Inner_sub_left (φ φ' ψ : typedForms E M p q) :
    g.l2Inner (φ - φ') ψ = g.l2Inner φ ψ - g.l2Inner φ' ψ := by
  rw [eq_sub_iff_add_eq, ← l2Inner_add_left, sub_add_cancel]

omit [T2Space M] in
/-- The `L²` inner product of a form with itself has nonnegative real part. It is real by
`l2Inner_symm`. -/
theorem l2Inner_self_nonneg (φ : typedForms E M p q) : 0 ≤ (g.l2Inner φ φ).re := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_nonneg _ _ _

/-- The `L²` inner product is definite. -/
theorem l2Inner_self_eq_zero {φ : typedForms E M p q} : g.l2Inner φ φ = 0 ↔ φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  constructor
  · intro h
    have h' := Hodge.l2_definite g.toFundamental (constantMetric E M) (compact_mixed _) h
    exact mixedCoordinates_injective (h'.trans (LinearMap.map_zero _).symm)
  · rintro rfl
    rw [← zero_smul ℂ (0 : typedForms E M p q), l2Inner_smul_left, zero_mul]

/-- The adjoint of `∂̄` is determined by the inner product. -/
theorem delBarAdjoint_unique (ψ : typedForms E M p (q + 1)) (χ : typedForms E M p q)
    (h : ∀ φ, g.l2Inner (typedDelBar E M p q φ) ψ = g.l2Inner φ χ) :
    χ = g.delBarAdjoint ψ := by
  refine sub_eq_zero.mp ((g.l2Inner_self_eq_zero).mp ?_)
  have hz (φ) : g.l2Inner φ χ = g.l2Inner φ (g.delBarAdjoint ψ) := by
    rw [← h, l2Inner_delBar]
  rw [l2Inner_sub_left, l2Inner_symm g χ, l2Inner_symm g (g.delBarAdjoint ψ), hz, sub_self]

/-- A form of type `(p, 0)` is harmonic exactly when `∂̄φ = 0`. -/
theorem mem_harmonicForms_zero {φ : typedForms E M p 0} :
    φ ∈ g.harmonicForms p 0 ↔ typedDelBar E M p 0 φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  let G := g.toFundamental
  let h := constantMetric E M
  let D := FormTopology.canonical (trivialData E M 𝐞)
  let v := (formEquiv 𝐞 p 0).symm φ
  have hm : φ ∈ g.harmonicForms p 0 ↔ v ∈ Hodge.harmonic G h p 0 := Submodule.mem_map_equiv _
  have hk : v ∈ Hodge.harmonic G h p 0 ↔ (trivialData E M 𝐞).dbar ⊤ p 0 v = 0 := by
    rw [Hodge.harmonic_eq G h D]
    exact (FrechetHodge.is_harmonic (Hodge.dolComplex G h D p) 0 v).trans (and_iff_left rfl)
  have h₁ : (trivialData E M 𝐞).dbar ⊤ p 0 v = 0 ↔ typedDelBar E M p 0 φ = 0 := by
    rw [← formEquiv_symm_typedDelBar]
    exact LinearEquiv.map_eq_zero_iff _
  rw [hm, hk, h₁]

/-- A form of type `(p, q + 1)` is harmonic exactly when `∂̄φ = 0` and `∂̄*φ = 0`. -/
theorem mem_harmonicForms_succ {φ : typedForms E M p (q + 1)} :
    φ ∈ g.harmonicForms p (q + 1) ↔
      typedDelBar E M p (q + 1) φ = 0 ∧ g.delBarAdjoint φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  let G := g.toFundamental
  let h := constantMetric E M
  let D := FormTopology.canonical (trivialData E M 𝐞)
  let v := (formEquiv 𝐞 p (q + 1)).symm φ
  have hm : φ ∈ g.harmonicForms p (q + 1) ↔ v ∈ Hodge.harmonic G h p (q + 1) :=
    Submodule.mem_map_equiv _
  have hk : v ∈ Hodge.harmonic G h p (q + 1) ↔ (trivialData E M 𝐞).dbar ⊤ p (q + 1) v = 0 ∧
      Hodge.dagger G h p q v = 0 := by
    rw [Hodge.harmonic_eq G h D]
    exact FrechetHodge.is_harmonic (Hodge.dolComplex G h D p) (q + 1) v
  have h₁ : (trivialData E M 𝐞).dbar ⊤ p (q + 1) v = 0 ↔ typedDelBar E M p (q + 1) φ = 0 := by
    rw [← formEquiv_symm_typedDelBar]
    exact LinearEquiv.map_eq_zero_iff _
  have h₂ : Hodge.dagger G h p q v = 0 ↔ g.delBarAdjoint φ = 0 :=
    (LinearEquiv.map_eq_zero_iff (formEquiv 𝐞 p q)).symm
  rw [hm, hk, h₁, h₂]

end ComplexGeometry.HermitianMetric
