module

public import ComplexGeometry.Manifold.Hermitian.Operators
public import ANNS.ChapterIII.LefschetzBidegrees

/-!
# Adjoints on forms of fixed degree

On a Hermitian manifold the Lefschetz operator `L φ = ω ∧ φ` has the pointwise adjoint `Λ`. On a
compact manifold `∂`, `∂̄` and `d` have adjoints for the `L²` inner product of forms of degree `k`,
and the inner product determines all of them.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

theorem wedgeOp_adjoint {n : ℕ} {A : OneOne.Mat n} (ha : A.PosDef) (u v : Alg n) :
    FiberHodge.metricGram A (FiberHodge.wedgeOp A u) v =
      FiberHodge.metricGram A u (FiberHodge.lower A v) :=
  (FiberHodge.metricGram_symm ha _ _).trans ((congrArg (starRingEnd ℂ)
    (FiberHodge.lower_adjoint ha v u).symm).trans (FiberHodge.metricGram_symm ha _ _).symm)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q k l : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- A form of mixed type of type `(p, q)` is the coordinate expression of a form of degree
`p + q`. -/
theorem mem_range_of_ofDegree {v : (trivialData E M e).MixedForm ⊤}
    (hv : (trivialData E M e).ofDegree p q v.val) (h : p + q = k) :
    v ∈ (totalCoordinates (M := M) e k).range := by
  subst h
  let w : (trivialData E M e).Form ⊤ p q := ⟨v.val, v.property, hv⟩
  refine ⟨(formEquiv e p q w).val, (totalCoordinates_typed e (formEquiv e p q w)).trans ?_⟩
  change (trivialData E M e).asMixed ⊤ p q ((formEquiv e p q).symm (formEquiv e p q w)) = v
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- An operator on forms of mixed type which sends typed forms of degree `k` to forms of degree `l`
sends all forms of degree `k` to forms of degree `l`. -/
theorem maps_total {T : Module.End ℂ ((trivialData E M e).MixedForm ⊤)}
    (hT : ∀ p q, p + q = k → ∀ v : (trivialData E M e).MixedForm ⊤,
      (trivialData E M e).ofDegree p q v.val → T v ∈ (totalCoordinates (M := M) e l).range)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    T (totalCoordinates e k φ) ∈ (totalCoordinates (M := M) e l).range := by
  rw [← sum_typeProjection φ, map_sum, map_sum]
  refine Submodule.sum_mem _ fun pq hpq ↦ ?_
  obtain rfl := Finset.mem_antidiagonal.mp hpq
  let ψ := typedProjection E M pq.1 pq.2 φ
  refine hT pq.1 pq.2 rfl _ ?_
  rw [show totalCoordinates e (pq.1 + pq.2) ((J₀).typeProjection pq.1 pq.2 φ) = _ from
    totalCoordinates_typed e ψ]
  exact ((formEquiv e pq.1 pq.2).symm ψ).property.2

/-- The operator on smooth forms induced by an operator on coordinates. -/
def descend (T : Module.End ℂ ((trivialData E M e).MixedForm ⊤))
    (hT : ∀ p q, p + q = k → ∀ v : (trivialData E M e).MixedForm ⊤,
      (trivialData E M e).ofDegree p q v.val → T v ∈ (totalCoordinates (M := M) e l).range) :
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ l :=
  (LinearEquiv.ofInjective (totalCoordinates (M := M) e l) (totalCoordinates_injective e)
    ).symm.toLinearMap ∘ₗ (T ∘ₗ totalCoordinates e k).codRestrict _ (maps_total e hT)

theorem totalCoordinates_descend (T : Module.End ℂ ((trivialData E M e).MixedForm ⊤))
    (hT : ∀ p q, p + q = k → ∀ v : (trivialData E M e).MixedForm ⊤,
      (trivialData E M e).ofDegree p q v.val → T v ∈ (totalCoordinates (M := M) e l).range)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalCoordinates e l (descend e T hT φ) = T (totalCoordinates e k φ) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (totalCoordinates (M := M) e l)
    (totalCoordinates_injective e)).apply_symm_apply _)

/-- The Lefschetz operator `L`, with values in degree `k + 2`. It is the product with the
fundamental form by `lefschetz_apply`. -/
def lefschetz : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2) :=
  descend e (Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤) fun p q h v hv ↦
    mem_range_of_ofDegree e (Hodge.wedge_type (g.toFundamental e) hv) (by omega)

/-- **The Lefschetz operator** is the product `ω ∧ φ`. -/
theorem lefschetz_apply (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) (t : Fin (k + 2) → E) :
    (g.lefschetz e φ).val x t = (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      g.complexFundamentalForm φ).val x (t ∘ Fin.cast (add_comm 2 k)) := by
  have h₁ := (mixedPoint_total e (g.lefschetz e φ) x).2 t
  have h₂ := (mixedPoint_total e (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
    g.complexFundamentalForm φ) x).2 (t ∘ Fin.cast (add_comm 2 k))
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  rw [lefschetz, totalCoordinates_descend, totalCoordinates_wedge]
  exact realize_cast (add_comm 2 k) _ (e ∘ t)

/-- The adjoint `Λ` of the Lefschetz operator. -/
def lefschetzAdjoint : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2) →ₗ[ℂ]
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k :=
  descend e (Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤) fun p q h v hv ↦ by
    by_cases h₀ : p = 0 ∨ q = 0
    · rw [Hodge.lower_zero (g.toFundamental e) hv h₀]
      exact Submodule.zero_mem _
    · exact mem_range_of_ofDegree e (Hodge.lower_type (g.toFundamental e) hv) (by omega)

/-- The adjoint of `∂̄` on forms of degree `k + 1`. -/
def delBarStar : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k :=
  descend e (Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤) fun p q h v hv ↦ by
    rcases q with _ | q
    · rw [Hodge.antiDag_zero _ _ hv]
      exact Submodule.zero_mem _
    · exact mem_range_of_ofDegree e (Hodge.antiDag_type _ _ hv) (by omega)

/-- The adjoint of `∂` on forms of degree `k + 1`. -/
def delStar : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k :=
  descend e (Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤) fun p q h v hv ↦ by
    rcases p with _ | p
    · rw [Hodge.holDag_zero _ hv]
      exact Submodule.zero_mem _
    · exact mem_range_of_ofDegree e (Hodge.holDag_type _ hv) (by omega)

/-- At every point `Λ` is the adjoint of the product with the fundamental form. -/
theorem point_wedgeE (u v : (trivialData E M e).MixedForm ⊤) (x : M) :
    Hodge.point (g.toFundamental e) (constantMetric E M e)
        (Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤ u) v x =
      Hodge.point (g.toFundamental e) (constantMetric E M e) u
        (Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ v) x := by
  have hp (u v : (trivialData E M e).MixedForm ⊤) :
      Hodge.point (g.toFundamental e) (constantMetric E M e) u v x =
        FiberHodge.metricGram ((g.toFundamental e).val x) (mixedPoint e u x) (mixedPoint e v x) :=
    g.mixed_point_eq_metricGram e u v x
  have h₁ : mixedPoint e (Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤ u) x =
      FiberHodge.wedgeOp ((g.toFundamental e).val x) (mixedPoint e u x) :=
    g.mixedPoint_symbol e FiberHodge.Natural.up u x
  have h₂ : mixedPoint e (Hodge.lowerE (g.toFundamental e) (trivialData E M e) ⊤ v) x =
      FiberHodge.lower ((g.toFundamental e).val x) (mixedPoint e v x) :=
    g.mixedPoint_symbol e FiberHodge.Natural.down v x
  rw [hp, hp, h₁, h₂]
  exact wedgeOp_adjoint ((g.toFundamental e).property.1 x) _ _

/-- The adjoint of `d` on forms of degree `k + 1`. -/
def extDerivStar : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ]
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k := g.delStar e + g.delBarStar e

theorem totalCoordinates_mextDeriv (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalCoordinates e (k + 1) (TauCeti.mextDerivₗ 𝓘(ℝ, E) k φ) =
      (Hodge.hol (constantMetric E M e) ⊤ + Hodge.anti (trivialData E M e) ⊤)
        (totalCoordinates e k φ) := by
  rw [mextDerivₗ_eq_del_add_delBar, LinearMap.map_add, totalCoordinates_del,
    totalCoordinates_delBar]
  rfl

theorem totalCoordinates_extDerivStar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    totalCoordinates e k (g.extDerivStar e φ) =
      (Hodge.holDag (g.toFundamental e) (trivialData E M e) ⊤ +
        Hodge.antiDag (g.toFundamental e) (constantMetric E M e) ⊤)
          (totalCoordinates e (k + 1) φ) := by
  rw [extDerivStar, LinearMap.add_apply, LinearMap.map_add, delStar, delBarStar,
    totalCoordinates_descend, totalCoordinates_descend]
  rfl

section Adjoint
variable [CompactSpace M] [T2Space M]

/-- The `L²` inner product on complex-valued forms of degree `k`, for the volume of the metric. It
is linear in `φ` and conjugate-linear in `ψ`. -/
def formInner (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : ℂ :=
  letI := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  Hodge.l2 (g.toFundamental e) (constantMetric E M e) (totalCoordinates e k φ)
    (totalCoordinates e k ψ)

omit [T2Space M] in
/-- On typed forms this is the inner product of `l2Inner`. -/
theorem formInner_typed (φ ψ : typedForms E M p q) :
    g.formInner e φ.val ψ.val = g.l2Inner e φ ψ := by
  rw [formInner, totalCoordinates_typed, totalCoordinates_typed]
  rfl

theorem formInner_delBar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    g.formInner e ((J₀).delBar φ) ψ = g.formInner e φ (g.delBarStar e ψ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [formInner, formInner, totalCoordinates_delBar, delBarStar, totalCoordinates_descend,
    Hodge.l2_symm, Hodge.l2_symm _ _ (totalCoordinates e k φ)]
  exact congrArg _ (Hodge.anti_formal (g.toFundamental e) (constantMetric E M e) _ _
    (Or.inl (compact_mixed e _))).symm

theorem formInner_del (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    g.formInner e ((J₀).del φ) ψ = g.formInner e φ (g.delStar e ψ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [formInner, formInner, totalCoordinates_del, delStar, totalCoordinates_descend,
    Hodge.l2_symm, Hodge.l2_symm _ _ (totalCoordinates e k φ)]
  exact congrArg _ (Hodge.hol_formal (g.toFundamental e) (constantMetric E M e) _ _
    (Or.inl (compact_mixed e _))).symm

omit [T2Space M] in
/-- **`Λ` is the adjoint of `L`.** -/
theorem formInner_lefschetz (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    g.formInner e (g.lefschetz e φ) ψ = g.formInner e φ (g.lefschetzAdjoint e ψ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [formInner, formInner, lefschetz, lefschetzAdjoint, totalCoordinates_descend,
    totalCoordinates_descend]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ g.point_wedgeE e _ _ x)

omit [T2Space M] in
theorem formInner_symm (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.formInner e φ ψ = conj (g.formInner e ψ φ) := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_symm _ _ _ _

omit [T2Space M] in
theorem formInner_smul_left (c : ℂ) (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.formInner e (c • φ) ψ = c * g.formInner e φ ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h₁ : g.formInner e ψ (c • φ) = conj c * g.formInner e ψ φ := by
    rw [formInner, LinearMap.map_smul]
    exact Hodge.l2_smul_right _ _ _ _ _
  rw [formInner_symm, h₁, map_mul, Complex.conj_conj, ← formInner_symm]

theorem formInner_add_left (φ φ' ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    g.formInner e (φ + φ') ψ = g.formInner e φ ψ + g.formInner e φ' ψ := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [formInner, LinearMap.map_add]
  exact Hodge.l2_add _ _ _ _ (compact_mixed e _)

omit [T2Space M] in
theorem formInner_self_nonneg (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    0 ≤ (g.formInner e φ φ).re := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact Hodge.l2_nonneg _ _ _

omit [T2Space M] in
/-- **The inner product as an integral.** The integrand is the pointwise inner product of
`point_total_eq_sum`. -/
theorem formInner_eq_integral [MeasurableSpace M] [BorelSpace M]
    (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : g.formInner e φ ψ =
      ∫ x, Hodge.point (g.toFundamental e) (constantMetric E M e) (totalCoordinates e k φ)
        (totalCoordinates e k ψ) x ∂HodgeVolume.dV (g.toFundamental e) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  rfl

/-- The inner product on forms of degree `k` is definite. -/
theorem formInner_self_eq_zero {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} :
    g.formInner e φ φ = 0 ↔ φ = 0 := by
  let := borel M
  have : BorelSpace M := ⟨rfl⟩
  constructor
  · intro h
    have h' := Hodge.l2_definite (g.toFundamental e) (constantMetric E M e) (compact_mixed e _) h
    exact totalCoordinates_injective e (h'.trans (LinearMap.map_zero _).symm)
  · rintro rfl
    rw [← zero_smul ℂ (0 : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k), formInner_smul_left, zero_mul]

/-- A form is determined by its inner products, so each adjoint is unique. -/
theorem formInner_ext {χ χ' : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : ∀ φ, g.formInner e φ χ = g.formInner e φ χ') : χ = χ' := by
  refine sub_eq_zero.mp ((g.formInner_self_eq_zero e).mp ?_)
  have hs (u v w : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
      g.formInner e (u - v) w = g.formInner e u w - g.formInner e v w := by
    rw [eq_sub_iff_add_eq, ← formInner_add_left, sub_add_cancel]
  rw [hs, formInner_symm e g χ, formInner_symm e g χ', h, sub_self]

/-- **The adjoint of `d`.** -/
theorem formInner_mextDeriv (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    g.formInner e (TauCeti.mextDerivₗ 𝓘(ℝ, E) k φ) ψ = g.formInner e φ (g.extDerivStar e ψ) := by
  rw [mextDerivₗ_eq_del_add_delBar, formInner_add_left, formInner_del, formInner_delBar,
    formInner_symm e g φ (g.extDerivStar e ψ), extDerivStar, LinearMap.add_apply,
    formInner_add_left, map_add, ← formInner_symm, ← formInner_symm]

omit [CompactSpace M] [T2Space M] in
/-- The pointwise formula for the inner product of forms of degree `k`, in an orthonormal basis `b`
of the tangent space at `x`. -/
theorem point_total_eq_sum (φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M)
    (b : Fin (n * 2) → E) (hb : ∀ l m, g.inner x (b l) (b m) = if l = m then 1 else 0) :
    Hodge.point (g.toFundamental e) (constantMetric E M e) (totalCoordinates e k φ)
        (totalCoordinates e k ψ) x =
      ∑ J : Fin k ↪o Fin (n * 2), φ.val x (b ∘ J) * conj (ψ.val x (b ∘ J)) := by
  refine (g.mixed_point_eq_metricGram e _ _ x).trans ?_
  refine (Lefschetz.metricGram_eq_sum_frame ((g.toFundamental e).property.1 x) (e ∘ b)
    (fun l m ↦ ?_) (mixedPoint_total e φ x).1 (mixedPoint_total e ψ x).1).trans ?_
  · refine (g.realInner_toFundamental e x (b l) (b m)).trans ?_
    rw [hb]
    split_ifs <;> simp
  · exact Finset.sum_congr rfl fun J _ ↦ congrArg₂ (fun a c ↦ a * conj c)
      ((mixedPoint_total e φ x).2 (b ∘ J)) ((mixedPoint_total e ψ x).2 (b ∘ J))

/-- On typed forms the adjoint of `∂̄` is the one of the orthogonal decomposition. -/
theorem delBarStar_typed (ψ : typedForms E M p (q + 1)) :
    g.delBarStar e (k := p + q) ψ.val = (g.delBarAdjoint e ψ).val := by
  refine totalCoordinates_injective e ?_
  rw [delBarStar, totalCoordinates_descend]
  refine Eq.trans ?_ (totalCoordinates_typed e (g.delBarAdjoint e ψ)).symm
  have h : totalCoordinates e (p + q + 1) ψ.val = mixedCoordinates e p (q + 1) ψ :=
    totalCoordinates_typed e ψ
  rw [h]
  change _ = (trivialData E M e).asMixed ⊤ p q
    ((formEquiv e p q).symm (formEquiv e p q (Hodge.dagger _ _ p q _)))
  rw [LinearEquiv.symm_apply_apply, Hodge.dagger_mixed]
  rfl

omit [CompactSpace M] [T2Space M] in
/-- The adjoint of `∂̄` vanishes on forms of type `(p, 0)`. -/
theorem delBarStar_eq_zero {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hφ : φ.IsOfType J₀ (k + 1) 0) : g.delBarStar e φ = 0 := by
  let ψ : typedForms E M (k + 1) 0 := ⟨φ, hφ⟩
  refine totalCoordinates_injective e ?_
  have h : totalCoordinates e (k + 1) φ = mixedCoordinates e (k + 1) 0 ψ :=
    totalCoordinates_typed e ψ
  rw [delBarStar, totalCoordinates_descend, h, LinearMap.map_zero]
  exact Hodge.antiDag_zero (g.toFundamental e) (constantMetric E M e) (p := k + 1)
    ((formEquiv e (k + 1) 0).symm ψ).property.2

end Adjoint

end ComplexGeometry.HermitianMetric
