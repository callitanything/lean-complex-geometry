module

public import ComplexGeometry.Manifold.Hermitian.KahlerIdentities
public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexDeRham

/-!
# Harmonic forms on compact Kähler manifolds

A form of degree `k` is harmonic if it is killed by `d` and by the adjoint of `d`. On a compact
Kähler manifold a form of type `(p, q)` is harmonic exactly when it is harmonic for `∂̄`, and every
form is the sum of a harmonic form, an exact form and the image of the adjoint of `d`. The proof
applies the decomposition for `∂̄` twice and uses that the Laplacian of `d` is twice that of `∂̄`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The harmonic forms of degree `k`: those killed by `d` and by its adjoint. In degree zero only
`d` occurs. -/
def harmonic : (k : ℕ) → Submodule ℂ (TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
  | 0 => LinearMap.ker (complexExtDeriv E M 0)
  | k + 1 => LinearMap.ker (complexExtDeriv E M (k + 1)) ⊓ LinearMap.ker (g.extDerivStar e)

theorem mem_harmonic_zero {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0} :
    φ ∈ g.harmonic e 0 ↔ TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 φ = 0 := Iff.rfl

theorem mem_harmonic_succ {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} :
    φ ∈ g.harmonic e (k + 1) ↔
      TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) φ = 0 ∧ g.extDerivStar e φ = 0 := Iff.rfl

theorem harmonic_le_closed : g.harmonic e k ≤ complexClosedForms E M k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
theorem formInner_zero_left (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : g.formInner e 0 φ = 0 := by
  rw [← zero_smul ℂ (0 : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k), formInner_smul_left, zero_mul]

omit [T2Space M] in
theorem formInner_zero_right (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : g.formInner e φ 0 = 0 := by
  rw [formInner_symm, formInner_zero_left, map_zero]

theorem eq_zero_of_formInner_re {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : (g.formInner e φ φ).re = 0) : φ = 0 := by
  refine (g.formInner_self_eq_zero e).mp (Complex.ext h ?_)
  exact Complex.conj_eq_iff_im.mp (g.formInner_symm e φ φ).symm

/-- The square of the adjoint of `∂̄` is zero. -/
theorem delBarStar_delBarStar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.delBarStar e (g.delBarStar e φ) = 0 := by
  refine g.formInner_ext e fun ψ ↦ ?_
  rw [← formInner_delBar, ← formInner_delBar, delBar_delBar, formInner_zero_left,
    formInner_zero_right]

/-- A form killed by a Laplacian is killed by the operators from which the Laplacian is formed. -/
theorem adjoint_eq_zero_of_laplacian {k : ℕ}
    {d' : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    {s' : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    {d : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    {s : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2) →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (h' : ∀ φ ψ, g.formInner e (d' φ) ψ = g.formInner e φ (s' ψ))
    (h : ∀ φ ψ, g.formInner e (d φ) ψ = g.formInner e φ (s ψ))
    {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (hφ : d' (s' φ) + s (d φ) = 0) :
    s' φ = 0 ∧ d φ = 0 := by
  have h₁ : g.formInner e (s' φ) (s' φ) + g.formInner e (d φ) (d φ) = 0 := by
    have h₂ : g.formInner e (s (d φ)) φ = g.formInner e (d φ) (d φ) := by
      rw [formInner_symm, ← h, ← formInner_symm]
    rw [← h', ← h₂, ← formInner_add_left, hφ, formInner_zero_left]
  have h₃ := congrArg Complex.re h₁
  have h₄ := g.formInner_self_nonneg e (s' φ)
  have h₅ := g.formInner_self_nonneg e (d φ)
  rw [Complex.add_re, Complex.zero_re] at h₃
  exact ⟨g.eq_zero_of_formInner_re e (by linarith), g.eq_zero_of_formInner_re e (by linarith)⟩

/-- A form killed by the Laplacian of `d` is harmonic. -/
theorem mem_harmonic_of_laplacian {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (h : TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.extDerivStar e φ) +
      g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) φ) = 0) :
    φ ∈ g.harmonic e (k + 1) := by
  obtain ⟨h₁, h₂⟩ := g.adjoint_eq_zero_of_laplacian e (d' := complexExtDeriv E M k)
    (s' := g.extDerivStar e) (d := complexExtDeriv E M (k + 1)) (s := g.extDerivStar e)
    (fun φ ψ ↦ g.formInner_mextDeriv e φ ψ) (fun φ ψ ↦ g.formInner_mextDeriv e φ ψ) h
  have h₃ : TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) φ = 0 := h₂
  exact (g.mem_harmonic_succ e (φ := φ)).mpr ⟨h₃, h₁⟩

section Typed

omit [CompactSpace M] [T2Space M] in
theorem typedDelBar_typedDelBar (φ : typedForms E M p q) :
    typedDelBar E M p (q + 1) (typedDelBar E M p q φ) = 0 := Subtype.ext (delBar_delBar φ.val)

theorem delBarAdjoint_delBarAdjoint (φ : typedForms E M p (q + 2)) :
    g.delBarAdjoint e (g.delBarAdjoint e φ) = 0 := by
  refine Subtype.ext ?_
  rw [← delBarStar_typed, ← delBarStar_typed]
  exact g.delBarStar_delBarStar e φ.val

theorem exists_decomposition (φ : typedForms E M p (q + 1)) :
    ∃ η ∈ g.harmonicForms e p (q + 1), ∃ (a : typedForms E M p q) (b : typedForms E M p (q + 2)),
      φ = η + (typedDelBar E M p q a + g.delBarAdjoint e b) := by
  have h : φ ∈ g.harmonicForms e p (q + 1) ⊔ (delBarRange E M p (q + 1) ⊔
      g.delBarAdjointRange e p (q + 1)) := by
    rw [(g.delBar_decomposition e p (q + 1)).2.1.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨η, hη, ζ, hζ, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hζ
  exact ⟨η, hη, a, b, rfl⟩

theorem exists_decomposition_zero (φ : typedForms E M p 0) :
    ∃ η ∈ g.harmonicForms e p 0, ∃ b : typedForms E M p 1, φ = η + g.delBarAdjoint e b := by
  have h : φ ∈ g.harmonicForms e p 0 ⊔ (delBarRange E M p 0 ⊔ g.delBarAdjointRange e p 0) := by
    rw [(g.delBar_decomposition e p 0).2.1.sup_eq_top]
    exact Submodule.mem_top
  rw [show delBarRange E M p 0 = ⊥ from rfl, bot_sup_eq] at h
  obtain ⟨η, hη, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨η, hη, b, rfl⟩

theorem typedDelBar_of_harmonic : ∀ {q : ℕ} {η : typedForms E M p q},
    η ∈ g.harmonicForms e p q → typedDelBar E M p q η = 0
  | 0, _, h => (g.mem_harmonicForms_zero e).mp h
  | _ + 1, _, h => ((g.mem_harmonicForms_succ e).mp h).1

/-- Every `∂̄a` is `∂̄∂̄*b`. -/
theorem exists_delBar_eq (a : typedForms E M p q) : ∃ b : typedForms E M p (q + 1),
    typedDelBar E M p q a = typedDelBar E M p q (g.delBarAdjoint e b) := by
  cases q with
  | zero =>
    obtain ⟨η, hη, b, rfl⟩ := g.exists_decomposition_zero e a
    exact ⟨b, (LinearMap.map_add _ _ _).trans
      ((congrArg (· + _) (g.typedDelBar_of_harmonic e hη)).trans (zero_add _))⟩
  | succ q =>
    obtain ⟨η, hη, c, b, rfl⟩ := g.exists_decomposition e a
    exact ⟨b, by rw [LinearMap.map_add, LinearMap.map_add, g.typedDelBar_of_harmonic e hη,
      typedDelBar_typedDelBar, zero_add, zero_add]⟩

/-- Every `∂̄*b` is `∂̄*∂̄c`. -/
theorem exists_delBarAdjoint_eq (b : typedForms E M p (q + 1)) : ∃ c : typedForms E M p q,
    g.delBarAdjoint e b = g.delBarAdjoint e (typedDelBar E M p q c) := by
  obtain ⟨η, hη, c, d, rfl⟩ := g.exists_decomposition e b
  exact ⟨c, by rw [LinearMap.map_add, LinearMap.map_add, ((g.mem_harmonicForms_succ e).mp hη).2,
    delBarAdjoint_delBarAdjoint, zero_add, add_zero]⟩

/-- **The Laplacian of `∂̄` in the decomposition.** A form of type `(p, q + 1)` is a harmonic form
for `∂̄` plus `(∂̄∂̄* + ∂̄*∂̄) ψ`. -/
theorem exists_delBar_laplacian (φ : typedForms E M p (q + 1)) :
    ∃ η ∈ g.harmonicForms e p (q + 1), ∃ ψ : typedForms E M p (q + 1),
      φ = η + (typedDelBar E M p q (g.delBarAdjoint e ψ) +
        g.delBarAdjoint e (typedDelBar E M p (q + 1) ψ)) := by
  obtain ⟨η, hη, a, b, rfl⟩ := g.exists_decomposition e φ
  obtain ⟨b₁, h₁⟩ := g.exists_delBar_eq e a
  obtain ⟨c₁, h₂⟩ := g.exists_delBarAdjoint_eq e b₁
  obtain ⟨c₂, h₃⟩ := g.exists_delBarAdjoint_eq e b
  obtain ⟨b₂, h₄⟩ := g.exists_delBar_eq e c₂
  refine ⟨η, hη, typedDelBar E M p q c₁ + g.delBarAdjoint e b₂, ?_⟩
  rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
    delBarAdjoint_delBarAdjoint, typedDelBar_typedDelBar, LinearMap.map_zero, LinearMap.map_zero,
    add_zero, zero_add, ← h₂, ← h₁, ← h₄, ← h₃]

theorem exists_delBar_laplacian_zero (φ : typedForms E M p 0) :
    ∃ η ∈ g.harmonicForms e p 0, ∃ ψ : typedForms E M p 0,
      φ = η + g.delBarAdjoint e (typedDelBar E M p 0 ψ) := by
  obtain ⟨η, hη, b, rfl⟩ := g.exists_decomposition_zero e φ
  obtain ⟨c, h⟩ := g.exists_delBarAdjoint_eq e b
  exact ⟨η, hη, c, by rw [h]⟩

omit [CompactSpace M] [T2Space M] in
/-- A closed typed form is `∂̄`-closed. -/
theorem _root_.ComplexGeometry.typedDelBar_of_closed {φ : typedForms E M p q}
    (h : φ.val ∈ complexClosedForms E M (p + q)) : typedDelBar E M p q φ = 0 := by
  have hd : (J₀).del φ.val + (J₀).delBar φ.val = 0 := by
    rw [← mextDerivₗ_eq_del_add_delBar]
    exact h
  have h₁ := congrArg ((J₀).typeProjection p (q + 1)) hd
  rw [map_add, map_zero, (isOfType_delBar φ.property).typeProjection_self,
    (isOfType_del φ.property).typeProjection_of_ne (by simp), zero_add] at h₁
  exact Subtype.ext h₁

end Typed

section Kahler

variable {g} (hg : g.IsKahler)
include hg

/-- The Laplacian of `∂̄` on a typed form is half the Laplacian of `d`. -/
theorem typed_laplacian (ψ : typedForms E M p (q + 1)) :
    (typedDelBar E M p q (g.delBarAdjoint e ψ) +
        g.delBarAdjoint e (typedDelBar E M p (q + 1) ψ)).val =
      (1 / 2 : ℂ) • (TauCeti.mextDerivₗ 𝓘(ℝ, E) (p + q) (g.extDerivStar e ψ.val) +
        g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) (p + q + 1) ψ.val)) := by
  have h := laplacian_eq_two_delBar e hg (k := p + q) ψ.val
  have h₁ : (J₀).delBar (g.delBarStar e (k := p + q) ψ.val) =
      (typedDelBar E M p q (g.delBarAdjoint e ψ)).val :=
    congrArg (J₀).delBar (g.delBarStar_typed e ψ)
  have h₂ : g.delBarStar e (k := p + q + 1) ((J₀).delBar ψ.val) =
      (g.delBarAdjoint e (typedDelBar E M p (q + 1) ψ)).val :=
    g.delBarStar_typed e (typedDelBar E M p (q + 1) ψ)
  rw [h₁, h₂] at h
  rw [h, smul_smul]
  norm_num

/-- The case of type `(p, q + 1)` of `typed_mem_harmonic`. -/
theorem typed_mem_harmonic_succ (η : typedForms E M p (q + 1))
    (hη : η ∈ g.harmonicForms e p (q + 1)) : η.val ∈ g.harmonic e (p + q + 1) := by
  refine g.mem_harmonic_of_laplacian e (k := p + q) ?_
  obtain ⟨h₁, h₂⟩ := (g.mem_harmonicForms_succ e).mp hη
  have h := typed_laplacian e hg η
  rw [h₁, h₂, LinearMap.map_zero, LinearMap.map_zero, add_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- The Laplacian of `∂̄` on forms of type `(k + 1, 0)`. -/
theorem typed_laplacian_zero (ψ : typedForms E M (k + 1) 0) :
    (g.delBarAdjoint e (typedDelBar E M (k + 1) 0 ψ)).val =
      (1 / 2 : ℂ) • (TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.extDerivStar e (k := k) ψ.val) +
        g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) ψ.val)) := by
  have h := laplacian_eq_two_delBar e hg (k := k) ψ.val
  have h₁ : g.delBarStar e (k := k) ψ.val = 0 := g.delBarStar_eq_zero e ψ.property
  have h₂ : g.delBarStar e (k := k + 1) ((J₀).delBar ψ.val) =
      (g.delBarAdjoint e (typedDelBar E M (k + 1) 0 ψ)).val :=
    g.delBarStar_typed e (typedDelBar E M (k + 1) 0 ψ)
  rw [h₁, h₂, LinearMap.map_zero, zero_add] at h
  rw [h, smul_smul]
  norm_num

theorem typed_mem_harmonic_zero (η : typedForms E M (k + 1) 0)
    (hη : η ∈ g.harmonicForms e (k + 1) 0) : η.val ∈ g.harmonic e (k + 1) := by
  refine g.mem_harmonic_of_laplacian e (k := k) ?_
  have h := typed_laplacian_zero e hg η
  rw [(g.mem_harmonicForms_zero e).mp hη, LinearMap.map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- A harmonic form for `∂̄` of type `(p, q)` is harmonic, in every degree. -/
theorem typed_mem_harmonic {η : typedForms E M p q} (hη : η ∈ g.harmonicForms e p q) :
    η.val ∈ g.harmonic e (p + q) := by
  cases q with
  | succ q => exact typed_mem_harmonic_succ e hg η hη
  | zero =>
    cases p with
    | succ p => exact typed_mem_harmonic_zero e hg η hη
    | zero =>
      have h := laplacian_eq_two_delBar_function e hg η.val
      have h₀ : (J₀).delBar η.val = 0 :=
        congrArg Subtype.val ((g.mem_harmonicForms_zero e).mp hη)
      rw [h₀, LinearMap.map_zero, smul_zero] at h
      refine (g.formInner_self_eq_zero e).mp ?_
      refine (g.formInner_mextDeriv e η.val _).trans ?_
      exact (congrArg (g.formInner e η.val) h).trans (g.formInner_zero_right e η.val)

/-- **Harmonic forms and `∂̄`.** On a compact Kähler manifold a form of type `(p, q)` is harmonic
exactly when it is harmonic for `∂̄`. -/
theorem mem_harmonic_iff {η : typedForms E M p q} :
    η.val ∈ g.harmonic e (p + q) ↔ η ∈ g.harmonicForms e p q := by
  refine ⟨fun h ↦ ?_, typed_mem_harmonic e hg⟩
  have hb := typedDelBar_of_closed (g.harmonic_le_closed e h)
  cases q with
  | zero => exact (g.mem_harmonicForms_zero e).mpr hb
  | succ q =>
    refine (g.mem_harmonicForms_succ e).mpr ⟨hb, Subtype.ext ?_⟩
    obtain ⟨h₁, h₂⟩ := (g.mem_harmonic_succ e (k := p + q)).mp h
    have hl := typed_laplacian e hg η
    rw [h₁, h₂, hb, LinearMap.map_zero, add_zero, LinearMap.map_zero, LinearMap.map_zero,
      add_zero, smul_zero] at hl
    refine (g.formInner_self_eq_zero e).mp ?_
    have hs := g.delBarStar_typed e η
    refine (congrArg (g.formInner e _) hs.symm).trans ?_
    refine (g.formInner_delBar e (k := p + q) _ η.val).symm.trans ?_
    exact (congrArg (fun u ↦ g.formInner e (k := p + q + 1) u η.val) hl).trans
      (g.formInner_zero_left e _)

/-- **The decomposition for `d`** of a typed form of positive degree on a compact Kähler manifold.
The harmonic part has the same type. -/
theorem exists_harmonic_typed {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hφ : φ.IsOfType J₀ p q) : ∃ η ∈ g.harmonic e (k + 1), η.IsOfType J₀ p q ∧
      ∃ (α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)),
        φ = η + (complexExtDeriv E M k α + g.extDerivStar e β) := by
  have hc (u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) (l : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1))
      (hu : u = (1 / 2 : ℂ) • (TauCeti.mextDerivₗ 𝓘(ℝ, E) k (g.extDerivStar e l) +
        g.extDerivStar e (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) l))) :
      ∃ (α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)),
        u = complexExtDeriv E M k α + g.extDerivStar e β :=
    ⟨(1 / 2 : ℂ) • g.extDerivStar e l, (1 / 2 : ℂ) • complexExtDeriv E M (k + 1) l, by
      rw [hu, LinearMap.map_smul, LinearMap.map_smul, smul_add]
      rfl⟩
  have hd := hφ.add_eq
  rcases q with _ | q
  · obtain rfl : p = k + 1 := by omega
    let ψ₀ : typedForms E M (k + 1) 0 := ⟨φ, hφ⟩
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian_zero e ψ₀
    obtain ⟨α, β, hu⟩ := hc _ ψ.val (typed_laplacian_zero e hg ψ)
    exact ⟨η.val, typed_mem_harmonic_zero e hg η hη, η.property, α, β,
      (congrArg Subtype.val h).trans (congrArg (η.val + ·) hu)⟩
  · obtain rfl : p + q = k := by omega
    let ψ₀ : typedForms E M p (q + 1) := ⟨φ, hφ⟩
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian e ψ₀
    obtain ⟨α, β, hu⟩ := hc _ ψ.val (typed_laplacian e hg ψ)
    exact ⟨η.val, typed_mem_harmonic_succ e hg η hη, η.property, α, β,
      (congrArg Subtype.val h).trans (congrArg (η.val + ·) hu)⟩

/-- **The Hodge decomposition of forms** of positive degree on a compact Kähler manifold: every
form is the sum of a harmonic form, an exact form and the image of the adjoint of `d`. -/
theorem exists_harmonic_decomposition (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    ∃ η ∈ g.harmonic e (k + 1), ∃ (α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
      (β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)),
        φ = η + (complexExtDeriv E M k α + g.extDerivStar e β) := by
  have ht (pq : ℕ × ℕ) (hpq : pq ∈ Finset.antidiagonal (k + 1)) :=
    exists_harmonic_typed e hg (isOfType_typeProjection (Finset.mem_antidiagonal.mp hpq) φ)
  choose! η hη ht α β h using ht
  refine ⟨∑ pq ∈ Finset.antidiagonal (k + 1), η pq, Submodule.sum_mem _ hη,
    ∑ pq ∈ Finset.antidiagonal (k + 1), α pq, ∑ pq ∈ Finset.antidiagonal (k + 1), β pq, ?_⟩
  rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact (sum_typeProjection φ).symm.trans (Finset.sum_congr rfl h)

/-- On a compact Kähler manifold every function is the sum of a harmonic function and the image
of the adjoint of `d`. -/
theorem exists_harmonic_decomposition_zero (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    ∃ η ∈ g.harmonic e 0, ∃ β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1,
      φ = η + g.extDerivStar e β := by
  let φ₀ : typedForms E M 0 0 := ⟨φ, TauCeti.SmoothForm.isOfType_zero_zero φ J₀⟩
  obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian_zero e φ₀
  refine ⟨η.val, typed_mem_harmonic e hg hη, (1 / 2 : ℂ) • complexExtDeriv E M 0 ψ.val, ?_⟩
  have hl := laplacian_eq_two_delBar_function e hg ψ.val
  have hs := g.delBarStar_typed e (typedDelBar E M 0 0 ψ)
  refine (congrArg Subtype.val h).trans (congrArg (η.val + ·) ?_)
  refine hs.symm.trans ?_
  refine Eq.trans ?_ (LinearMap.map_smul _ _ _).symm
  refine Eq.trans ?_ (congrArg ((1 / 2 : ℂ) • ·) hl).symm
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  rfl

omit hg in
/-- In the decomposition of a closed form the term `d*β` vanishes. -/
theorem closed_decomposition {φ η : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    {α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} {β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ ∈ complexClosedForms E M (k + 1)) (hη : η ∈ complexClosedForms E M (k + 1))
    (h : φ = η + (complexExtDeriv E M k α + g.extDerivStar e β)) :
    φ = η + complexExtDeriv E M k α := by
  have hα : complexExtDeriv E M k α ∈ complexClosedForms E M (k + 1) :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) k) α
  have hβ : g.extDerivStar e β ∈ complexClosedForms E M (k + 1) := by
    have hs : g.extDerivStar e β = φ - η - complexExtDeriv E M k α := by rw [h]; abel
    rw [hs]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hφ hη) hα
  have h₀ : g.extDerivStar e β = 0 := by
    refine (g.formInner_self_eq_zero e).mp ?_
    rw [← formInner_mextDeriv]
    exact (congrArg (fun u ↦ g.formInner e u β) hβ).trans (g.formInner_zero_left e β)
  rw [h, h₀, add_zero]

omit hg in
/-- A harmonic form which is exact is zero. -/
theorem eq_zero_of_harmonic_exact {η : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hη : η ∈ g.harmonic e k) (h : η ∈ complexExactForms E M k) : η = 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    obtain ⟨α, rfl⟩ := h
    refine (g.formInner_self_eq_zero e).mp ?_
    refine (g.formInner_mextDeriv e α _).trans ?_
    rw [((g.mem_harmonic_succ e).mp hη).2, formInner_zero_right]

/-- **Harmonic representatives of typed classes.** On a compact Kähler manifold a closed form of
type `(p, q)` is a harmonic form of the same type plus an exact form. -/
theorem exists_harmonic_representative {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType J₀ p q) (hc : φ ∈ complexClosedForms E M k) :
    ∃ η ∈ g.harmonic e k, η.IsOfType J₀ p q ∧ φ - η ∈ complexExactForms E M k := by
  cases k with
  | zero => exact ⟨φ, hc, hφ, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ k =>
    obtain ⟨η, hη, ht, α, β, h⟩ := exists_harmonic_typed e hg hφ
    refine ⟨η, hη, ht, α, ?_⟩
    rw [closed_decomposition e hc (g.harmonic_le_closed e hη) h, add_sub_cancel_left]

/-- **Harmonic representatives.** On a compact Kähler manifold every closed form is a sum of
harmonic forms of types `(p, q)` plus an exact form. -/
theorem exists_typed_representatives {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hc : φ ∈ complexClosedForms E M k) :
    ∃ η : ℕ × ℕ → TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k,
      (∀ pq ∈ Finset.antidiagonal k, η pq ∈ g.harmonic e k ∧ (η pq).IsOfType J₀ pq.1 pq.2) ∧
        φ - ∑ pq ∈ Finset.antidiagonal k, η pq ∈ complexExactForms E M k := by
  cases k with
  | zero =>
    refine ⟨fun _ ↦ φ, fun pq hpq ↦ ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ : pq.1 = 0 ∧ pq.2 = 0 := by
        have := Finset.mem_antidiagonal.mp hpq
        omega
      rw [h₁, h₂]
      exact ⟨hc, TauCeti.SmoothForm.isOfType_zero_zero φ J₀⟩
    · rw [show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton, sub_self]
      exact Submodule.zero_mem _
  | succ k =>
    have ht (pq : ℕ × ℕ) (hpq : pq ∈ Finset.antidiagonal (k + 1)) :=
      exists_harmonic_typed e hg
        (isOfType_typeProjection (Finset.mem_antidiagonal.mp hpq) φ)
    choose! η hη ht α β h using ht
    refine ⟨η, fun pq hpq ↦ ⟨hη pq hpq, ht pq hpq⟩, ?_⟩
    have hs : φ = ∑ pq ∈ Finset.antidiagonal (k + 1), η pq +
        (complexExtDeriv E M k (∑ pq ∈ Finset.antidiagonal (k + 1), α pq) +
          g.extDerivStar e (∑ pq ∈ Finset.antidiagonal (k + 1), β pq)) := by
      rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (sum_typeProjection φ).symm.trans (Finset.sum_congr rfl h)
    have hcl : ∑ pq ∈ Finset.antidiagonal (k + 1), η pq ∈ complexClosedForms E M (k + 1) :=
      Submodule.sum_mem _ fun pq hpq ↦ g.harmonic_le_closed e (hη pq hpq)
    refine ⟨∑ pq ∈ Finset.antidiagonal (k + 1), α pq, ?_⟩
    rw [closed_decomposition e hc hcl hs, add_sub_cancel_left]

end Kahler

end ComplexGeometry.HermitianMetric
