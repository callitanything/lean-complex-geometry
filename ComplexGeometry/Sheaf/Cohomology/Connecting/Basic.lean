module

import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Oka.ModuleFlasque
import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# The long exact sequence of complex vector spaces

Forget the structure sheaf action using the exactness result for sheaves of
modules. Naturality of the connecting map for multiplication by constants
recovers the complex action in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

variable (hS : S.ShortExact)

/-- The connecting homomorphism with its natural complex linear structure. -/
def moduleCohomologyδ (hS : S.ShortExact) (q : ℕ) :
    moduleCohomology S.X₃ q →ₗ[ℂ] moduleCohomology S.X₁ (q + 1) where
  toFun := Sheaf.H.δ (Oka.Grauert.under_exact hS) q (q + 1) rfl
  map_add' := by
    intro x y
    exact (Sheaf.H.δ (Oka.Grauert.under_exact hS) q (q + 1) rfl).map_add x y
  map_smul' := by
    intro c x
    change Sheaf.H.δ (Oka.Grauert.under_exact hS) q (q + 1) rfl
      (Sheaf.H.map (additiveSheafMap (scalarEnd S.X₃ c)) q x) =
      Sheaf.H.map (additiveSheafMap (scalarEnd S.X₁ c)) (q + 1)
        (Sheaf.H.δ (Oka.Grauert.under_exact hS) q (q + 1) rfl x)
    let T := S.map (SheafOfModules.toSheaf _)
    let α : T ⟶ T := ShortComplex.homMk
      (additiveSheafMap (scalarEnd S.X₁ c)) (additiveSheafMap (scalarEnd S.X₂ c))
      (additiveSheafMap (scalarEnd S.X₃ c)) (by
        change (SheafOfModules.toSheaf _).map (scalarEnd S.X₁ c) ≫
          (SheafOfModules.toSheaf _).map S.f = (SheafOfModules.toSheaf _).map S.f ≫
          (SheafOfModules.toSheaf _).map (scalarEnd S.X₂ c)
        rw [← Functor.map_comp, ← Functor.map_comp, scalarEnd_naturality]) (by
        change (SheafOfModules.toSheaf _).map (scalarEnd S.X₂ c) ≫
          (SheafOfModules.toSheaf _).map S.g = (SheafOfModules.toSheaf _).map S.g ≫
          (SheafOfModules.toSheaf _).map (scalarEnd S.X₃ c)
        rw [← Functor.map_comp, ← Functor.map_comp, scalarEnd_naturality])
    exact Sheaf.H.δ_naturality q (q + 1) rfl (Oka.Grauert.under_exact hS)
      (Oka.Grauert.under_exact hS) α x

include hS

theorem moduleCohomologyMap_injective_zero :
    Function.Injective (moduleCohomologyMap 0 S.f) := by
  let : Mono (additiveSheafMap S.f) := (Oka.Grauert.under_exact hS).mono_f
  let : Mono (additiveSheafMap S.f).hom := inferInstance
  let : Mono ((additiveSheafMap S.f).hom.app (op (⊤ : Opens M))) := inferInstance
  have hi := (AddCommGrpCat.mono_iff_injective
    ((additiveSheafMap S.f).hom.app (op (⊤ : Opens M)))).mp inferInstance
  intro x y hxy
  apply (moduleCohomologyZero S.X₁).injective
  apply hi
  change S.f.val.app (op ⊤) (moduleCohomologyZero S.X₁ x) =
    S.f.val.app (op ⊤) (moduleCohomologyZero S.X₁ y)
  rw [← moduleCohomologyZero_naturality, ← moduleCohomologyZero_naturality, hxy]

theorem moduleCohomologyMap_exact (q : ℕ) :
    Function.Exact (moduleCohomologyMap q S.f) (moduleCohomologyMap q S.g) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂' (Oka.Grauert.under_exact hS) q)

theorem moduleCohomologyMap_exact_δ (q : ℕ) :
    Function.Exact (moduleCohomologyMap q S.g) (moduleCohomologyδ hS q) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃' (Oka.Grauert.under_exact hS) q (q + 1) rfl)

theorem moduleCohomologyδ_exact (q : ℕ) :
    Function.Exact (moduleCohomologyδ hS q) (moduleCohomologyMap (q + 1) S.f) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₁' (Oka.Grauert.under_exact hS) q (q + 1) rfl)

omit hS in
/-- The connecting map is natural for maps of short exact sequences. -/
theorem moduleCohomologyδ_naturality
    {S T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) (q : ℕ) (x : moduleCohomology S.X₃ q) :
    moduleCohomologyδ hT q (moduleCohomologyMap q f.τ₃ x) =
      moduleCohomologyMap (q + 1) f.τ₁ (moduleCohomologyδ hS q x) :=
  Sheaf.H.δ_naturality q (q + 1) rfl (Oka.Grauert.under_exact hS) (Oka.Grauert.under_exact hT)
    ((SheafOfModules.toSheaf _).mapShortComplex.map f) x

end ComplexGeometry
