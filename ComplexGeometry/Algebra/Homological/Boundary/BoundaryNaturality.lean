module

public import ComplexGeometry.Algebra.Homological.Resolution.HorseshoeComparison
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedBoundary
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of the connecting maps for all right derived functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

open InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact) (φ : S ⟶ T)

open HomologicalComplex

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

theorem rightDerivedδ_naturality (q : ℕ) :
    rightDerivedδ h F q ≫ (F.rightDerived (q+1)).map φ.τ₁ =
      (F.rightDerived q).map φ.τ₃ ≫ rightDerivedδ k F q := by
  have hd := HomologySequence.δ_naturality (mappedRowsMap h k φ F)
    (mapped_shortExact h F) (mapped_shortExact k F) q (q+1) rfl
  rw [rightDerivedδ,rightDerivedδ,Category.assoc,Category.assoc,firstIso_inv_naturality h k φ,
    ← Category.assoc _ _ (firstIso k F (q+1)).inv,hd,
    ← Category.assoc ((F.rightDerived q).map _),lastIso_hom_naturality h k φ,
    Category.assoc,Category.assoc]

/-- Naturality of the connecting map on the left exact functor itself. -/
theorem rightDerivedBoundary_naturality [PreservesFiniteLimits F] :
    rightDerivedBoundary h F ≫ (F.rightDerived 1).map φ.τ₁ =
      F.map φ.τ₃ ≫ rightDerivedBoundary k F := by
  rw [rightDerivedBoundary,rightDerivedBoundary,Category.assoc,
    ← Category.assoc (F.map _),F.rightDerivedZeroIsoSelf.inv.naturality,Category.assoc]
  exact congrArg (F.rightDerivedZeroIsoSelf.inv.app S.X₃ ≫ ·) (rightDerivedδ_naturality h k φ F 0)

end ComplexGeometry
