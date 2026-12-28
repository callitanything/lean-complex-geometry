module

public import ComplexGeometry.Sheaf.Function.Structure

/-!
# Scalar endomorphisms of holomorphic modules

A complex scalar acts on all opens by the corresponding constant function.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Multiplication by the constant function, as a morphism of modules. -/
def scalarEnd (c : ℂ) : A ⟶ A where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦
            (show (holomorphicStructureSheaf E M).obj.obj U from
              (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M))) • s
          map_add' := by
            intro x y
            exact smul_add _ x y
          map_smul' := by
            intro r s
            rw [RingHom.id_apply, ← mul_smul, ← mul_smul]
            congr 1
            apply Subtype.ext
            funext x
            exact mul_comm _ _
        }
      naturality := by
        intro U V f
        ext s
        change (show (holomorphicStructureSheaf E M).obj.obj V from
          (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (unop V : Opens M))) • A.val.map f s =
          A.val.map f ((show (holomorphicStructureSheaf E M).obj.obj U from
            (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M))) • s)
        rw [A.val.map_smul]
        rfl
    }

theorem scalarEnd_app (c : ℂ) (U : Opens M) (s : A.val.obj (op U)) :
    (scalarEnd A c).val.app (op U) s =
      (show (holomorphicStructureSheaf E M).obj.obj (op U) from
        (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E U)) • s := by
  rfl

@[simp]
theorem scalarEnd_one : scalarEnd A 1 = 𝟙 A := by
  ext U s
  change (1 : (holomorphicStructureSheaf E M).obj.obj U) • s = s
  exact one_smul _ _

theorem scalarEnd_add (c d : ℂ) :
    scalarEnd A (c + d) = scalarEnd A c + scalarEnd A d := by
  ext U s
  change ((show (holomorphicStructureSheaf E M).obj.obj U from
    (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M))) +
    (show (holomorphicStructureSheaf E M).obj.obj U from
    (⟨fun _ ↦ d, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M)))) • s = _
  exact add_smul _ _ _

theorem scalarEnd_mul (c d : ℂ) :
    scalarEnd A (c * d) = scalarEnd A d ≫ scalarEnd A c := by
  ext U s
  change ((show (holomorphicStructureSheaf E M).obj.obj U from
    (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M))) *
    (show (holomorphicStructureSheaf E M).obj.obj U from
    (⟨fun _ ↦ d, contMDiff_const⟩ : HolomorphicFunction E (unop U : Opens M)))) • s = _
  exact mul_smul _ _ _

variable {A} {B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem scalarEnd_naturality (f : A ⟶ B) (c : ℂ) :
    scalarEnd A c ≫ f = f ≫ scalarEnd B c := by
  ext U s
  exact (f.val.app U).hom.map_smul _ s

end ComplexGeometry
