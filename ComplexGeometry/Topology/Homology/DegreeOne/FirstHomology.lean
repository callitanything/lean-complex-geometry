module

import ComplexGeometry.Algebra.LinearMap.HomologyEmbedding
public import ComplexGeometry.Topology.Homology.Singular.SingularPresentation
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The first integral singular homology group

The group is the underlying additive group of the first homology object
in Mathlib, with integral coefficients in the universe of the space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Function

namespace ComplexGeometry

universe u

/-- The integral singular homology group in degree `n`. -/
abbrev IntegralHomology (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj Singular.integerCoefficients.{u}).obj
    (TopCat.of X)

/-- The first integral singular homology group. -/
abbrev FirstHomology (X : Type u) [TopologicalSpace X] := IntegralHomology X 1

namespace Singular

variable (X : Type u) [TopologicalSpace X]

/-- The explicit presentation by cycles in the quotient of edges by
singular triangle boundaries computes Mathlib's first homology. -/
theorem exists_firstHomology_equiv_cycles :
    ∃ e : FirstHomology X ≃+ Cycles X, ∀ z : (chains X).cycles 1,
      (e (((chains X).homologyπ 1) z)).val = project X (((chains X).iCycles 1) z) := by
  let S := (chains X).sc' 2 1 0
  have h₂ : (ComplexShape.down ℕ).prev 1 = 2 := (ComplexShape.down ℕ).prev_eq' (by decide)
  have h₀ : (ComplexShape.down ℕ).next 1 = 0 := (ComplexShape.down ℕ).next_eq' (by decide)
  let i := (chains X).homologyIsoSc' 2 1 0 h₂ h₀
  let j := (chains X).cyclesIsoSc' 2 1 0 h₂ h₀
  obtain ⟨f, hf, hr, hπ⟩ := exists_homology_embedding_with_cycles S (project X) project_eq_zero_iff
  have hmem (x : EdgeQuotient X) : x ∈ f.range ↔ x ∈ Cycles X := by
    obtain ⟨y, rfl⟩ := project_surjective X x
    change project X y ∈ f.range ↔ boundary X (project X y) = 0
    rw [hr, boundary_project, map_eq_zero_iff _ (coordinates (vertexEquiv X)).injective]
    rfl
  let g := f.codRestrict (Cycles X) (fun x ↦ (hmem _).mp ⟨x, rfl⟩)
  have hg : Bijective g := by
    refine ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hmem x.val).mpr x.property
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨i.toLinearEquiv.toAddEquiv.trans (AddEquiv.ofBijective g hg), fun z ↦ ?_⟩
  change f ((i.hom) (((chains X).homologyπ 1) z)) = _
  have hi : i.hom (((chains X).homologyπ 1) z) = S.homologyπ (j.hom z) :=
    ConcreteCategory.congr_hom ((chains X).π_homologyIsoSc'_hom 2 1 0 h₂ h₀) z
  have hj : S.iCycles (j.hom z) = ((chains X).iCycles 1) z :=
    ConcreteCategory.congr_hom ((chains X).cyclesIsoSc'_hom_iCycles 2 1 0 h₂ h₀) z
  rw [hi, hπ, hj]

/-- The identification in the edge presentation, fixed on every cycle. -/
def firstHomologyEquivCycles : FirstHomology X ≃+ Cycles X :=
  (exists_firstHomology_equiv_cycles X).choose

theorem firstHomologyEquivCycles_homologyπ (z : (chains X).cycles 1) :
    (firstHomologyEquivCycles X (((chains X).homologyπ 1) z)).val =
      project X (((chains X).iCycles 1) z) :=
  (exists_firstHomology_equiv_cycles X).choose_spec z

end Singular

end ComplexGeometry
