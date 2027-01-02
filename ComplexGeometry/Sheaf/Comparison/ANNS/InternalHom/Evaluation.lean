module

public import ANNS.ChapterII.InternalHomSheaf
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Scalar

/-!
# Internal Hom maps determined by the action on sections
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

open ANNS.ChapterII.Ringed
open scoped Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} (L : LineCocycle E M ι) (K : LineCocycle E M κ)
namespace SheafMatch

variable {U V W : Opens M}
abbrev base (U : Opens M) := (coordinateAtlas E M e).scalarSheaf.obj.obj (op U)
abbrev sec (L : LineCocycle E M ι) (U : Opens M) := (changeBase E M e L.moduleSheaf).val.obj (op U)

def applyAt (a : (L.homLine K).sectionsOn U) (i : V ≤ U) :
    sec E M e L V →ₗ[base E M e V] sec E M e K V where
  toFun s :=
    let t : L.sectionsOn V := s
    let b := (L.homLine K).restrictSections i a
    (⟨_,(L.restrict V).hom_mul_mem (K.restrict V) b.property t.property⟩ : K.sectionsOn V)
  map_add' s t := by
    apply Subtype.ext
    funext z
    exact mul_add (a.val (Opens.inclusion i z)) ((show L.sectionsOn V from s).val z)
      ((show L.sectionsOn V from t).val z)
  map_smul' r s := by
    apply Subtype.ext
    funext z
    exact mul_left_comm (a.val (Opens.inclusion i z)) ((functionsEquiv E M e V r) z)
      ((show L.sectionsOn V from s).val z)

def internal (U : Opens M) :
    sec E M e (L.homLine K) U →ₗ[base E M e U]
      (InternalHom.homSheaf (X := (coordinateAtlas E M e).object.space.toRingedSpace)
        (changeBase E M e L.moduleSheaf) (changeBase E M e K.moduleSheaf)).val.obj (op U) where
  toFun a := (⟨fun i ↦ applyAt E M e L K a i.property, fun _ _ _ ↦ rfl⟩ : maps E M e L K U)
  map_add' a b := by
    apply InternalHom.ext
    intro T i s
    apply Subtype.ext
    funext z
    exact add_mul ((show (L.homLine K).sectionsOn U from a).val (Opens.inclusion i z))
      ((show (L.homLine K).sectionsOn U from b).val (Opens.inclusion i z))
      ((show L.sectionsOn T from s).val z)
  map_smul' r a := by
    apply InternalHom.ext
    intro T i s
    apply Subtype.ext
    funext z
    exact mul_assoc ((functionsEquiv E M e U r) (Opens.inclusion i z))
      ((show (L.homLine K).sectionsOn U from a).val (Opens.inclusion i z))
      ((show L.sectionsOn T from s).val z)

end SheafMatch

end ComplexGeometry.ANNSComparison
