module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
public import ComplexGeometry.Manifold.Hermitian.HarmonicForms
public import ComplexGeometry.Manifold.Hermitian.Bundle
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Independence

/-! # Dolbeault cohomology of typed forms

The quotient of closed smooth `(p, q)`-forms by exact forms is isomorphic to the cohomology of
holomorphic `p`-forms on a compact Hausdorff complex manifold.

The current typed-form constructions take both the model space and the manifold in `Type`. The
comparison with sheaf cohomology additionally uses the current universe-zero sheaf and cohomology
constructions. The quotient itself is defined from closed and exact typed forms. -/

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
  {p q : ℕ}

local notation "𝐞" => modelCoordinates E

variable (E M p q) in
/-- The `∂̄`-closed smooth forms of type `(p, q)`. -/
abbrev typedDolbeaultCycles := LinearMap.ker (typedDelBar E M p q)

variable (E M p q) in
/-- The Dolbeault class of a `∂̄`-closed form of type `(p, q)` on a compact Hausdorff complex
manifold, in the cohomology of the sheaf of holomorphic `p`-forms. No Kähler metric is required. -/
@[expose] def typedDolbeaultClass : typedDolbeaultCycles E M p q →ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  (scalarDolbeaultEquiv E M 𝐞 p q).toLinearMap ∘ₗ
    NonnegativeCohomology.classOf ((trivialData E M 𝐞).dbar ⊤ p)
      (fun _ v ↦ (trivialData E M 𝐞).dbar_square v) q ∘ₗ
    ((formEquiv 𝐞 p q).symm.toLinearMap ∘ₗ (LinearMap.ker (typedDelBar E M p q)).subtype
      ).codRestrict _ fun φ ↦ by
        change (trivialData E M 𝐞).dbar ⊤ p q ((formEquiv 𝐞 p q).symm φ.val) = 0
        rw [← formEquiv_symm_typedDelBar, show typedDelBar E M p q φ.val = 0 from φ.property,
          LinearEquiv.map_zero]

variable (E M p q) in
/-- The `∂̄`-exact forms inside the closed forms. This is zero in degree zero. -/
abbrev typedDolbeaultBoundaries : Submodule ℂ (typedDolbeaultCycles E M p q) :=
  NonnegativeCohomology.boundaries (typedDelBar E M p)
    (fun _ φ ↦ typedDelBar_typedDelBar φ) q

variable (E M p q) in
/-- The quotient of closed forms of type `(p, q)` by the exact forms. -/
abbrev typedDolbeaultCohomology :=
  typedDolbeaultCycles E M p q ⧸ typedDolbeaultBoundaries E M p q

variable (E M p q) in
/-- The quotient class of a closed form of type `(p, q)`. -/
@[expose] def typedDolbeaultClassOf : typedDolbeaultCycles E M p q →ₗ[ℂ]
    typedDolbeaultCohomology E M p q := (typedDolbeaultBoundaries E M p q).mkQ

omit [CompactSpace M] [T2Space M] in
/-- In degree zero there are no boundaries. -/
theorem typedDolbeaultBoundaries_zero : typedDolbeaultBoundaries E M p 0 = ⊥ := rfl

omit [CompactSpace M] [T2Space M] in
/-- An exact typed form represents zero in Dolbeault cohomology. -/
theorem typedDolbeaultClassOf_exact (ψ : typedForms E M p q) :
    typedDolbeaultClassOf E M p (q + 1)
      ⟨typedDelBar E M p q ψ, typedDelBar_typedDelBar ψ⟩ = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨ψ, rfl⟩

variable (E M p q) in
/-- The Dolbeault isomorphism from the cohomology of typed forms to sheaf cohomology on a compact
Hausdorff complex manifold. No Kähler metric is required. It is built from
`ANNSComparison.scalarDolbeaultEquiv`, which is by definition an instance of
`ANNSComparison.encodedEquiv`. For that comparison, `ANNSComparison.FormSheaf.encodedEquiv_classOf`
gives the sign `(-1)^(q(q+1)/2)` relative to the composite of `q` connecting maps, after the
coefficients are identified with closed forms of type `(p, 0)`. See the section on cup products and
Serre duality in `Conventions.md`. The model space and the manifold are in `Type`. The target uses
the universe-zero sheaf of holomorphic forms and module cohomology. -/
@[expose] def typedDolbeaultEquiv : typedDolbeaultCohomology E M p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E M p) q :=
  NonnegativeCohomology.cohomologyEquiv (typedDelBar E M p)
    (fun _ φ ↦ typedDelBar_typedDelBar φ) ((trivialData E M 𝐞).dbar ⊤ p)
    (fun _ v ↦ (trivialData E M 𝐞).dbar_square v)
    (fun q ↦ (formEquiv 𝐞 p q).symm)
    (fun _ φ ↦ formEquiv_symm_typedDelBar φ) q ≪≫ₗ scalarDolbeaultEquiv E M 𝐞 p q

/-- On a compact Hausdorff complex manifold, the Dolbeault isomorphism sends a closed form's
quotient class to its Dolbeault class. No Kähler metric is required. -/
theorem typedDolbeaultEquiv_class (φ : typedDolbeaultCycles E M p q) :
    typedDolbeaultEquiv E M p q
      (typedDolbeaultClassOf E M p q φ) = typedDolbeaultClass E M p q φ := rfl

/-- On a compact Hausdorff complex manifold, closed typed forms whose difference is exact have the
same Dolbeault class. No Kähler metric is required. -/
theorem typedDolbeaultClass_eq {φ ψ : typedDolbeaultCycles E M p q}
    (h : φ.val - ψ.val ∈ delBarRange E M p q) :
    typedDolbeaultClass E M p q φ = typedDolbeaultClass E M p q ψ := by
  refine sub_eq_zero.mp ((LinearMap.map_sub _ φ ψ).symm.trans ?_)
  generalize hχ : φ - ψ = χ
  replace h : χ.val ∈ delBarRange E M p q := hχ ▸ h
  refine (congrArg (scalarDolbeaultEquiv E M 𝐞 p q) ?_).trans (LinearEquiv.map_zero _)
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  cases q with
  | zero =>
    have h₀ : χ = 0 := Subtype.ext h
    rw [h₀, LinearMap.map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨a, ha⟩ := h
    refine ⟨(formEquiv 𝐞 p q).symm a, Subtype.ext ?_⟩
    change (trivialData E M 𝐞).dbar ⊤ p q ((formEquiv 𝐞 p q).symm a) =
      (formEquiv 𝐞 p (q + 1)).symm χ.val
    rw [← formEquiv_symm_typedDelBar, ha]

end ComplexGeometry
