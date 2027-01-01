module

public import ComplexGeometry.Manifold.Hermitian.HodgeDecomposition
public import ComplexGeometry.Manifold.Hermitian.Bundle
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault

/-!
# Hodge pieces and the cohomology of holomorphic forms

On a compact Kähler manifold the space `H^{p,q}` of de Rham classes is isomorphic to the cohomology
of degree `q` of the sheaf of holomorphic `p`-forms. The isomorphism sends the class of a closed
form of type `(p, q)` to the Dolbeault class of the same form, so it does not depend on the metric.
It uses linear coordinates on the model space, and independence of them is not proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open FormComparison ANNSComparison HermitianMetric
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {g : HermitianMetric E M} {p q : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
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
    (hc : φ.val ∈ complexClosedForms E M (p + q)) : ∃ η ∈ g.harmonicForms e p q,
      φ.val - η.val ∈ complexExactForms E M (p + q) ∧ φ - η ∈ delBarRange E M p q := by
  have hb := typedDelBar_of_closed hc
  cases q with
  | zero =>
    exact ⟨φ, (g.mem_harmonicForms_zero e).mpr hb, by rw [sub_self]; exact Submodule.zero_mem _,
      by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ q =>
    obtain ⟨η, hη, ψ, h⟩ := g.exists_delBar_laplacian e φ
    let u := typedDelBar E M p q (g.delBarAdjoint e ψ)
    let w := g.delBarAdjoint e (typedDelBar E M p (q + 1) ψ)
    have hw : typedDelBar E M p (q + 1) w = 0 := by
      have h₁ := congrArg (typedDelBar E M p (q + 1)) h
      rw [LinearMap.map_add, LinearMap.map_add, hb, g.typedDelBar_of_harmonic e hη,
        typedDelBar_typedDelBar, zero_add, zero_add] at h₁
      exact h₁.symm
    have hw₀ : w = 0 := by
      refine (g.l2Inner_self_eq_zero e).mp ?_
      refine (g.l2Inner_delBar e w (typedDelBar E M p (q + 1) ψ)).symm.trans ?_
      rw [hw, ← formInner_typed]
      exact g.formInner_zero_left e _
    have hs : φ = η + u := by
      refine h.trans (congrArg (η + ·) ?_)
      change u + w = u
      rw [hw₀, add_zero]
    refine ⟨η, hη, ?_, ⟨g.delBarAdjoint e ψ, ?_⟩⟩
    · have hl := typed_laplacian e hg ψ
      have hd : φ.val = η.val +
          (complexExtDeriv E M (p + q) ((1 / 2 : ℂ) • g.extDerivStar e ψ.val) +
            g.extDerivStar e ((1 / 2 : ℂ) • complexExtDeriv E M (p + q + 1) ψ.val)) := by
        refine (congrArg Subtype.val h).trans (congrArg (η.val + ·) (hl.trans ?_))
        rw [LinearMap.map_smul, LinearMap.map_smul, smul_add]
        rfl
      have hx := closed_decomposition e (k := p + q) (φ := φ.val) (η := η.val) hc
        (g.harmonic_le_closed e (typed_mem_harmonic e hg hη)) hd
      exact ⟨_, (sub_eq_of_eq_add' hx).symm⟩
    · exact (sub_eq_of_eq_add' hs).symm

/-- The map from harmonic forms of type `(p, q)` to `H^{p,q}`. -/
def harmonicToPiece : g.harmonicForms e p q →ₗ[ℂ] hodgePiece E M (p + q) p q where
  toFun η := ⟨_, class_mem_hodgePiece η.val
    (g.harmonic_le_closed e (typed_mem_harmonic e hg η.property))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem harmonicToPiece_bijective :
    Function.Bijective (harmonicToPiece e hg (p := p) (q := q)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun η h ↦ ?_, fun a ↦ ?_⟩
  · have h₁ := deRhamClass_eq_zero_iff.mp (congrArg Subtype.val h)
    exact Subtype.ext (Subtype.ext
      (g.eq_zero_of_harmonic_exact e (typed_mem_harmonic e hg η.property) h₁))
  · obtain ⟨φ, hφ, h⟩ := (mem_hodgePiece rfl).mp a.property
    obtain ⟨η, hη, hx, -⟩ := exists_common_representative e hg ⟨φ.val, hφ⟩ φ.property
    exact ⟨⟨η, hη⟩, Subtype.ext ((deRhamClass_eq_iff.mpr hx).symm.trans h)⟩

end HermitianMetric

variable (E M p q) in
/-- The Dolbeault class of a `∂̄`-closed form of type `(p, q)`, in the cohomology of the sheaf of
holomorphic `p`-forms. -/
def typedDolbeaultClass : LinearMap.ker (typedDelBar E M p q) →ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  (scalarDolbeaultEquiv E M e p q).toLinearMap ∘ₗ
    NonnegativeCohomology.classOf ((trivialData E M e).dbar ⊤ p)
      (fun _ v ↦ (trivialData E M e).dbar_square v) q ∘ₗ
    ((formEquiv e p q).symm.toLinearMap ∘ₗ (LinearMap.ker (typedDelBar E M p q)).subtype
      ).codRestrict _ fun φ ↦ by
        change (trivialData E M e).dbar ⊤ p q ((formEquiv e p q).symm φ.val) = 0
        rw [← formEquiv_symm_typedDelBar, show typedDelBar E M p q φ.val = 0 from φ.property,
          LinearEquiv.map_zero]

theorem typedDolbeaultClass_eq {φ ψ : LinearMap.ker (typedDelBar E M p q)}
    (h : φ.val - ψ.val ∈ delBarRange E M p q) :
    typedDolbeaultClass E M e p q φ = typedDolbeaultClass E M e p q ψ := by
  refine sub_eq_zero.mp ((LinearMap.map_sub _ φ ψ).symm.trans ?_)
  generalize hχ : φ - ψ = χ
  replace h : χ.val ∈ delBarRange E M p q := hχ ▸ h
  refine (congrArg (scalarDolbeaultEquiv E M e p q) ?_).trans (LinearEquiv.map_zero _)
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  cases q with
  | zero =>
    have h₀ : χ = 0 := Subtype.ext h
    rw [h₀, LinearMap.map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨a, ha⟩ := h
    refine ⟨(formEquiv e p q).symm a, Subtype.ext ?_⟩
    change (trivialData E M e).dbar ⊤ p q ((formEquiv e p q).symm a) =
      (formEquiv e p (q + 1)).symm χ.val
    rw [← formEquiv_symm_typedDelBar, ha]

variable (g) in
/-- The Dolbeault class of a harmonic form. -/
def harmonicToCohomology : g.harmonicForms e p q →ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  typedDolbeaultClass E M e p q ∘ₗ (g.harmonicForms e p q).subtype.codRestrict _ fun η ↦
    g.typedDelBar_of_harmonic e η.property

theorem harmonicToCohomology_bijective :
    Function.Bijective (harmonicToCohomology e g (p := p) (q := q)) := by
  let F := Hodge.harmonicIso (g.toFundamental e) (constantMetric E M e) p q ≪≫ₗ
    scalarDolbeaultEquiv E M e p q
  let N : g.harmonicForms e p q ≃
      Hodge.harmonic (g.toFundamental e) (constantMetric E M e) p q :=
    { toFun := fun η ↦
        ⟨(formEquiv e p q).symm η.val, (g.mem_harmonicForms_iff e η.val).mp η.property⟩
      invFun := fun v ↦ ⟨formEquiv e p q v.val, ⟨v.val, v.property, rfl⟩⟩
      left_inv := fun η ↦ Subtype.ext ((formEquiv e p q).apply_symm_apply η.val)
      right_inv := fun v ↦ Subtype.ext ((formEquiv e p q).symm_apply_apply v.val) }
  exact (N.trans F.toEquiv).bijective

variable (hg : g.IsKahler)
include hg

/-- **Hodge pieces and holomorphic forms.** On a compact Kähler manifold `H^{p,q}` is isomorphic to
`H^q(X, Ω^p)`. -/
def hodgePieceEquiv : hodgePiece E M (p + q) p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  (LinearEquiv.ofBijective _ (harmonicToPiece_bijective e hg)).symm ≪≫ₗ
    LinearEquiv.ofBijective _ (harmonicToCohomology_bijective e (g := g))

/-- The isomorphism sends the class of a closed form of type `(p, q)` to its Dolbeault class. It is
therefore independent of the metric. -/
theorem hodgePieceEquiv_class (φ : typedForms E M p q)
    (hc : φ.val ∈ complexClosedForms E M (p + q)) :
    hodgePieceEquiv e hg ⟨_, class_mem_hodgePiece φ hc⟩ =
      typedDolbeaultClass E M e p q ⟨φ, typedDelBar_of_closed hc⟩ := by
  obtain ⟨η, hη, hx, hy⟩ := exists_common_representative e hg φ hc
  have h : LinearEquiv.ofBijective _ (harmonicToPiece_bijective e hg) ⟨η, hη⟩ =
      (⟨_, class_mem_hodgePiece φ hc⟩ : hodgePiece E M (p + q) p q) :=
    Subtype.ext (deRhamClass_eq_iff.mpr hx).symm
  rw [← h, hodgePieceEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (typedDolbeaultClass_eq e hy).symm

end ComplexGeometry
