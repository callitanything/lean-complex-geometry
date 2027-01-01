module

public import ComplexGeometry.Manifold.Hermitian.HodgeDolbeault

/-!
# The `∂∂̄`-lemma

On a compact Kähler manifold a closed form of type `(p, q)` of degree at least two which is exact
for `∂`, for `∂̄` or for `d` has the form `∂∂̄u`. The proof uses the decomposition for `∂̄`, the
equality of the Laplacians of `∂` and `∂̄`, and the relation `∂̄∂* + ∂*∂̄ = 0`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation ANNS.ChapterIII.ComplexGeometry
open FormComparison ANNSComparison TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {g : HermitianMetric E M} (hg : g.IsKahler) {p q k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
include hg

/-- On a Kähler manifold `∂̄` and `∂*` anticommute. -/
theorem delBar_delStar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    (J₀).delBar (g.delStar e φ) + g.delStar e ((J₀).delBar φ) = 0 := by
  refine totalCoordinates_injective e ?_
  have h := LinearMap.congr_fun (adjoint_anticomm
    (R := Module.End ℂ ((trivialData E M e).MixedForm ⊤))
    (b := Hodge.anti (trivialData E M e) ⊤)
    (a' := Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤)
    (l := Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤)
    (Hodge.anti_square (trivialData E M e) ⊤)
    (Hodge.formula_179 (g.toFundamental e) (constantMetric E M e)
      ((g.isKahler_iff e).mp hg) ⊤).2.1) (totalCoordinates e (k + 1) φ)
  rw [LinearMap.map_add, totalCoordinates_delBar, delStar, delStar, totalCoordinates_descend,
    totalCoordinates_descend, totalCoordinates_delBar, LinearMap.map_zero]
  exact h

variable [CompactSpace M] [T2Space M]

/-- On a compact Kähler manifold a typed form of positive degree is a `∂̄`-closed form plus the
Laplacian of `∂` of another form. -/
theorem exists_del_laplacian {a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (ha : a.IsOfType J₀ p q) : ∃ η ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1),
      (J₀).delBar η = 0 ∧
        a = η + ((J₀).del (g.delStar e ψ) + g.delStar e ((J₀).del ψ)) := by
  have hd := ha.add_eq
  rcases q with _ | q
  · obtain rfl : p = k + 1 := by omega
    let a₀ : typedForms E M (k + 1) 0 := ⟨a, ha⟩
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian_zero e a₀
    refine ⟨η.val, ψ.val, congrArg Subtype.val (g.typedDelBar_of_harmonic e hη), ?_⟩
    have h₁ : g.delBarStar e (k := k) ψ.val = 0 := g.delBarStar_eq_zero e ψ.property
    have h₂ : g.delBarStar e (k := k + 1) ((J₀).delBar ψ.val) =
        (g.delBarAdjoint e (typedDelBar E M (k + 1) 0 ψ)).val :=
      g.delBarStar_typed e (typedDelBar E M (k + 1) 0 ψ)
    have hl := laplacian_del_eq_delBar e hg (k := k) ψ.val
    rw [h₁, h₂, LinearMap.map_zero, zero_add] at hl
    exact (congrArg Subtype.val h).trans (congrArg (η.val + ·) hl.symm)
  · obtain rfl : p + q = k := by omega
    let a₀ : typedForms E M p (q + 1) := ⟨a, ha⟩
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian e a₀
    refine ⟨η.val, ψ.val, congrArg Subtype.val (g.typedDelBar_of_harmonic e hη), ?_⟩
    have h₁ : (J₀).delBar (g.delBarStar e (k := p + q) ψ.val) =
        (typedDelBar E M p q (g.delBarAdjoint e ψ)).val :=
      congrArg (J₀).delBar (g.delBarStar_typed e ψ)
    have h₂ : g.delBarStar e (k := p + q + 1) ((J₀).delBar ψ.val) =
        (g.delBarAdjoint e (typedDelBar E M p (q + 1) ψ)).val :=
      g.delBarStar_typed e (typedDelBar E M p (q + 1) ψ)
    have hl := laplacian_del_eq_delBar e hg (k := p + q) ψ.val
    rw [h₁, h₂] at hl
    exact (congrArg Subtype.val h).trans (congrArg (η.val + ·) hl.symm)

omit hg in
theorem eq_zero_of_del_delStar {v : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (h : (J₀).del (g.delStar e v) = 0) : g.delStar e v = 0 := by
  refine (g.formInner_self_eq_zero e).mp ?_
  rw [← formInner_del, h, formInner_zero_left]

/-- On a compact Kähler manifold a `∂̄`-exact form `∂̄a` with `∂∂̄a = 0`, for `a` of positive
degree and of a type, is `∂∂̄`-exact. -/
theorem exists_del_delBar {a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (ha : a.IsOfType J₀ p q)
    (h : (J₀).del ((J₀).delBar a) = 0) :
    ∃ u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, (J₀).delBar a = (J₀).del ((J₀).delBar u) := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨η, ψ, hη, rfl⟩ := exists_del_laplacian e hg ha
  let w := g.delStar e ((J₀).delBar ((J₀).del ψ))
  have h₁ : (J₀).delBar ((J₀).del (g.delStar e ψ)) =
      -(J₀).del ((J₀).delBar (g.delStar e ψ)) :=
    eq_neg_of_add_eq_zero_right (del_delBar_add_delBar_del (g.delStar e ψ))
  have h₂ : (J₀).delBar (g.delStar e ((J₀).del ψ)) = -w :=
    eq_neg_of_add_eq_zero_left (delBar_delStar e hg ((J₀).del ψ))
  have hs : (J₀).delBar (η + ((J₀).del (g.delStar e ψ) + g.delStar e ((J₀).del ψ))) =
      -(J₀).del ((J₀).delBar (g.delStar e ψ)) + -w := by
    rw [LinearMap.map_add, LinearMap.map_add, hη, h₁, h₂, zero_add]
  have hw : w = 0 := by
    refine eq_zero_of_del_delStar e ?_
    rw [hs, LinearMap.map_add, LinearMap.map_neg, LinearMap.map_neg, del_del, neg_zero, zero_add]
      at h
    exact neg_eq_zero.mp h
  refine ⟨-g.delStar e ψ, ?_⟩
  rw [hs, hw, neg_zero, add_zero, LinearMap.map_neg, LinearMap.map_neg]

/-- On a compact Kähler manifold a function `f` with `∂∂̄f = 0` satisfies `∂̄f = 0`. -/
theorem delBar_eq_zero_of_function {f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0}
    (h : (J₀).del ((J₀).delBar f) = 0) : (J₀).delBar f = 0 := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h₁ := lefschetzAdjoint_del_one e hg ((J₀).delBar f)
  rw [h, LinearMap.map_zero] at h₁
  have h₂ : g.delBarStar e ((J₀).delBar f) = 0 :=
    (smul_eq_zero.mp h₁.symm).resolve_left Complex.I_ne_zero
  refine (g.formInner_self_eq_zero e).mp ?_
  rw [formInner_delBar, h₂, formInner_zero_right]

omit hg [CompactSpace M] [T2Space M] in
/-- The operator `∂̄` commutes with the projection to typed components, up to the shift of types. -/
theorem _root_.ComplexGeometry.delBar_component (a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).typeProjection p (q + 1) ((J₀).delBar a) = (J₀).delBar ((J₀).typeProjection p q a) := by
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := (J₀).typeProjection p (q + 1) ∘ₗ (J₀).delBar)
    (f' := (J₀).delBar ∘ₗ (J₀).typeProjection p q) fun r s φ hφ ↦ ?_) a
  change (J₀).typeProjection p (q + 1) ((J₀).delBar φ) = (J₀).delBar ((J₀).typeProjection p q φ)
  by_cases h : (p, q) = (r, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [(isOfType_delBar hφ).typeProjection_self, hφ.typeProjection_self]
  · rw [hφ.typeProjection_of_ne h, map_zero, (isOfType_delBar hφ).typeProjection_of_ne]
    intro h'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact h (by rw [h₁, Nat.succ_injective h₂])

omit hg [CompactSpace M] [T2Space M] in
/-- The operator `∂` commutes with the projection to typed components, up to the shift of types. -/
theorem _root_.ComplexGeometry.del_component (a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).typeProjection (p + 1) q ((J₀).del a) = (J₀).del ((J₀).typeProjection p q a) := by
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := (J₀).typeProjection (p + 1) q ∘ₗ (J₀).del)
    (f' := (J₀).del ∘ₗ (J₀).typeProjection p q) fun r s φ hφ ↦ ?_) a
  change (J₀).typeProjection (p + 1) q ((J₀).del φ) = (J₀).del ((J₀).typeProjection p q φ)
  by_cases h : (p, q) = (r, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [(isOfType_del hφ).typeProjection_self, hφ.typeProjection_self]
  · rw [hφ.typeProjection_of_ne h, map_zero, (isOfType_del hφ).typeProjection_of_ne]
    intro h'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact h (by rw [Nat.succ_injective h₁, h₂])

omit hg [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem _root_.ComplexGeometry.closed_of_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hx : φ ∈ complexExactForms E M (k + 1)) : φ ∈ complexClosedForms E M (k + 1) := by
  obtain ⟨α, rfl⟩ := hx
  exact LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) k) α

omit hg [CompactSpace M] [T2Space M] in
theorem _root_.ComplexGeometry.delBar_component_zero (a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).typeProjection p 0 ((J₀).delBar a) = 0 :=
  LinearMap.congr_fun (linearMap_ext_typed (f := (J₀).typeProjection p 0 ∘ₗ (J₀).delBar) (f' := 0)
    fun _ _ _ hφ ↦ (isOfType_delBar hφ).typeProjection_of_ne (by simp)) a

omit hg [CompactSpace M] [T2Space M] in
/-- A closed form with a type is killed by `∂`. -/
theorem _root_.ComplexGeometry.del_eq_zero_of_closed
    {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType J₀ p q)
    (hc : φ ∈ complexClosedForms E M k) : (J₀).del φ = 0 := by
  have hd : (J₀).del φ + (J₀).delBar φ = 0 := by
    rw [← mextDerivₗ_eq_del_add_delBar]
    exact hc
  have h₁ := congrArg ((J₀).typeProjection (p + 1) q) hd
  rw [map_add, map_zero, (isOfType_del hφ).typeProjection_self,
    (isOfType_delBar hφ).typeProjection_of_ne (by simp), add_zero] at h₁
  exact h₁

omit hg [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
theorem _root_.ComplexGeometry.conjForm_add (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm (φ + ψ) = conjForm φ + conjForm ψ := map_add (TauCeti.SmoothForm.mapCoeff _) φ ψ

omit hg [CompactSpace M] [T2Space M] in
/-- Conjugation exchanges `∂` and `∂̄`. -/
theorem _root_.ComplexGeometry.delBar_conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).delBar (conjForm φ) = conjForm ((J₀).del φ) := by
  let f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) :=
    { toFun := fun φ ↦ conjForm ((J₀).delBar (conjForm φ))
      map_add' := fun φ ψ ↦ by rw [conjForm_add, map_add, conjForm_add]
      map_smul' := fun c φ ↦ by
        rw [conjForm_smul, map_smul, conjForm_smul, Complex.conj_conj]
        rfl }
  have h : f = (J₀).del := linearMap_ext_typed fun p q φ hφ ↦ by
    have hd := complexExtDeriv_conjForm φ
    have h₁ : (J₀).del (conjForm φ) + (J₀).delBar (conjForm φ) =
        conjForm ((J₀).del φ) + conjForm ((J₀).delBar φ) := by
      rw [← mextDerivₗ_eq_del_add_delBar, ← conjForm_add, ← mextDerivₗ_eq_del_add_delBar]
      exact hd
    have h₂ := congrArg ((J₀).typeProjection q (p + 1)) h₁
    have hc := isOfType_conjForm hφ
    rw [map_add, map_add, (isOfType_del hc).typeProjection_of_ne (by simp),
      (isOfType_delBar hc).typeProjection_self,
      (isOfType_conjForm (isOfType_del hφ)).typeProjection_self,
      (isOfType_conjForm (isOfType_delBar hφ)).typeProjection_of_ne (by simp), zero_add,
      add_zero] at h₂
    change conjForm ((J₀).delBar (conjForm φ)) = _
    rw [h₂, conjForm_conjForm]
  have h₃ := congrArg conjForm (LinearMap.congr_fun h φ)
  exact (conjForm_conjForm _).symm.trans h₃

omit hg [CompactSpace M] [T2Space M] in
theorem _root_.ComplexGeometry.del_conjForm (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).del (conjForm φ) = conjForm ((J₀).delBar φ) := by
  have h := delBar_conjForm (conjForm φ)
  rw [conjForm_conjForm] at h
  rw [h, conjForm_conjForm]

/-- **The `∂∂̄`-lemma for `∂̄`-exact forms.** On a compact Kähler manifold a closed form of type
`(p, q)` and degree at least two which is exact for `∂̄` is `∂∂̄u` for a smooth form `u`. -/
theorem del_delBar_of_delBar_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ.IsOfType J₀ p q) (hc : φ ∈ complexClosedForms E M (k + 2))
    {a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (ha : φ = (J₀).delBar a) :
    ∃ u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (J₀).del ((J₀).delBar u) := by
  have hp := hφ.typeProjection_self
  rcases q with _ | q
  · rw [ha, delBar_component_zero, ← ha] at hp
    exact ⟨0, by rw [← hp, map_zero, map_zero]⟩
  · rw [ha, delBar_component, ← ha] at hp
    have ht := isOfType_typeProjection (p := p) (q := q) (by have := hφ.add_eq; omega) a
    have h₀ := del_eq_zero_of_closed hφ hc
    rw [← hp] at h₀ ⊢
    exact exists_del_delBar hg ht h₀

/-- **The `∂∂̄`-lemma for `∂`-exact forms.** On a compact Kähler manifold a closed form of type
`(p, q)` and degree at least two which is exact for `∂` is `∂∂̄u` for a smooth form `u`. -/
theorem del_delBar_of_del_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ.IsOfType J₀ p q) (hc : φ ∈ complexClosedForms E M (k + 2))
    {a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (ha : φ = (J₀).del a) :
    ∃ u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (J₀).del ((J₀).delBar u) := by
  obtain ⟨u, hu⟩ := del_delBar_of_delBar_exact hg (isOfType_conjForm hφ)
    (conjClosed ⟨φ, hc⟩).property (a := conjForm a) (by rw [ha, delBar_conjForm])
  refine ⟨-conjForm u, ?_⟩
  have h := congrArg conjForm hu
  rw [conjForm_conjForm, ← delBar_conjForm, ← del_conjForm] at h
  rw [h, map_neg, map_neg]
  exact eq_neg_of_add_eq_zero_right (del_delBar_add_delBar_del (conjForm u))

/-- On a compact Kähler manifold a form of type `(p, q)` which is exact for `d` is exact for
`∂̄`. -/
theorem exists_delBar_of_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hφ : φ.IsOfType J₀ p q) (hx : φ ∈ complexExactForms E M (k + 1)) :
    ∃ a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (J₀).delBar a := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc := closed_of_exact hx
  have key {p q : ℕ} (φ : typedForms E M p q) (hc : φ.val ∈ complexClosedForms E M (p + q))
      (hx : φ.val ∈ complexExactForms E M (p + q)) : φ ∈ delBarRange E M p q := by
    obtain ⟨η, hη, h₁, h₂⟩ := exists_common_representative e hg φ hc
    have h₀ : η.val = 0 := g.eq_zero_of_harmonic_exact e (typed_mem_harmonic e hg hη) (by
      have h := Submodule.sub_mem _ hx h₁
      rwa [sub_sub_cancel] at h)
    have h₃ : η = 0 := Subtype.ext h₀
    rwa [h₃, sub_zero] at h₂
  have hd := hφ.add_eq
  rcases q with _ | q
  · obtain rfl : p = k + 1 := by omega
    let φ₀ : typedForms E M (k + 1) 0 := ⟨φ, hφ⟩
    have h : φ₀ = 0 := key φ₀ hc hx
    exact ⟨0, (congrArg Subtype.val h).trans (map_zero _).symm⟩
  · obtain rfl : p + q = k := by omega
    let φ₀ : typedForms E M p (q + 1) := ⟨φ, hφ⟩
    obtain ⟨a, ha⟩ := key φ₀ hc hx
    exact ⟨a.val, (congrArg Subtype.val ha).symm⟩

/-- **The `∂∂̄`-lemma for `d`-exact forms.** On a compact Kähler manifold an exact form of type
`(p, q)` and degree at least two is `∂∂̄u` for a smooth form `u`. -/
theorem del_delBar_of_exact {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    (hφ : φ.IsOfType J₀ p q) (hx : φ ∈ complexExactForms E M (k + 2)) :
    ∃ u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, φ = (J₀).del ((J₀).delBar u) := by
  obtain ⟨a, ha⟩ := exists_delBar_of_exact hg hφ hx
  exact del_delBar_of_delBar_exact hg hφ (closed_of_exact hx) ha

omit hg [CompactSpace M] [T2Space M] in
/-- If a form of type `(p + 1, q + 1)` is `∂∂̄u`, then `u` can be replaced by its component of type
`(p, q)`. -/
theorem _root_.ComplexGeometry.exists_typed_potential {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)}
    {u : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType J₀ (p + 1) (q + 1)) (h : φ = (J₀).del ((J₀).delBar u)) :
    ∃ v : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k, v.IsOfType J₀ p q ∧
      φ = (J₀).del ((J₀).delBar v) := by
  refine ⟨(J₀).typeProjection p q u,
    isOfType_typeProjection (by have := hφ.add_eq; omega) u, ?_⟩
  rw [← delBar_component, ← del_component, ← h, hφ.typeProjection_self]

/-- **The `∂∂̄`-lemma in degree one, for `∂̄`-exact forms.** On a compact Kähler manifold a closed
one-form of type `(1, 0)` or `(0, 1)` which is exact for `∂̄` is zero. -/
theorem eq_zero_of_delBar_exact_one {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hφ : φ.IsOfType J₀ p q) (hc : φ ∈ complexClosedForms E M 1)
    {f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0} (hf : φ = (J₀).delBar f) : φ = 0 := by
  have h := del_eq_zero_of_closed hφ hc
  rw [hf] at h ⊢
  exact delBar_eq_zero_of_function hg h

/-- **The `∂∂̄`-lemma in degree one, for `∂`-exact forms.** On a compact Kähler manifold a closed
one-form of type `(1, 0)` or `(0, 1)` which is exact for `∂` is zero. -/
theorem eq_zero_of_del_exact_one {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hφ : φ.IsOfType J₀ p q) (hc : φ ∈ complexClosedForms E M 1)
    {f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0} (hf : φ = (J₀).del f) : φ = 0 := by
  have h := eq_zero_of_delBar_exact_one hg (isOfType_conjForm hφ) (conjClosed ⟨φ, hc⟩).property
    (f := conjForm f) (by rw [hf, delBar_conjForm])
  rw [← conjForm_conjForm φ, h]
  exact map_zero (TauCeti.SmoothForm.mapCoeff _)

/-- **The `∂∂̄`-lemma in degree one, for `d`-exact forms.** On a compact Kähler manifold an exact
one-form of type `(1, 0)` or `(0, 1)` is zero. -/
theorem eq_zero_of_exact_one {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hφ : φ.IsOfType J₀ p q) (hx : φ ∈ complexExactForms E M 1) : φ = 0 := by
  obtain ⟨f, hf⟩ := exists_delBar_of_exact hg hφ hx
  exact eq_zero_of_delBar_exact_one hg hφ (closed_of_exact hx) hf

end ComplexGeometry.HermitianMetric
