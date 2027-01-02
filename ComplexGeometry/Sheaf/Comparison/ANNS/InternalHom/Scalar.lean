module

public import ANNS.ChapterII.InternalHomTensorIso
import ComplexGeometry.LineBundle.Morphism.HomOnOfFrame
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Local scalar maps on a free module of rank one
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

abbrev maps (U : Opens M) :=
  ↥(InternalHom.sections (X := (coordinateAtlas E M e).object.space.toRingedSpace)
    (changeBase E M e L.moduleSheaf) (changeBase E M e K.moduleSheaf) U)
variable {U V W : Opens M}

def app (f : maps E M e L K U) (i : V ≤ U) : L.sectionsOn V →ₗ[HolomorphicFunction E V] K.sectionsOn V where
  toFun s := InternalHom.atOpen f i s
  map_add' := map_add (InternalHom.atOpen f i)
  map_smul' g s := by
    obtain ⟨r,rfl⟩ := (functionsEquiv E M e V).surjective g
    exact map_smul (InternalHom.atOpen f i) (show (coordinateAtlas E M e).scalarSheaf.obj.obj (op V) from r)
      (show (changeBase E M e L.moduleSheaf).val.obj (op V) from s)

theorem natural (f : maps E M e L K U) (i : V ≤ U) (j : W ≤ V) (s : L.sectionsOn V) :
    K.restrictSections j (app E M e L K f i s) =
      app E M e L K f (j.trans i) (L.restrictSections j s) :=
  InternalHom.natural f i j s

def scalar (f : maps E M e L K U) (x : U) : ℂ :=
  (app E M e L K f (inf_le_left (a := U) (b := L.domain (L.indexAt x.val)))
    (L.localFrame inf_le_right)).val ⟨x.val,x.property,L.mem_domain x.val⟩

theorem app_apply (f : maps E M e L K U) (i : V ≤ U) (s : L.sectionsOn V) (x : V) :
    (app E M e L K f i s).val x = scalar E M e L K f (Opens.inclusion i x) * s.val x := by
  let a := L.indexAt x.val
  let T : Opens M := V ⊓ L.domain a
  let B : Opens M := U ⊓ L.domain a
  let z : T := ⟨x.val, x.property, L.mem_domain x.val⟩
  let t := L.restrictSections (inf_le_left : T ≤ V) s
  let frame := L.localFrame (inf_le_right : T ≤ L.domain a)
  let g := L.localCoeffEquiv (inf_le_right : T ≤ L.domain a) t
  have hr : g • frame = t := (L.localCoeffEquiv (inf_le_right : T ≤ L.domain a)).symm_apply_apply t
  have he := congrFun (congrArg Subtype.val
    (map_smul (app E M e L K f (inf_le_left.trans i : T ≤ U)) g frame)) z
  rw [hr] at he
  have hu := congrFun (congrArg Subtype.val (natural E M e L K f i (inf_le_left : T ≤ V) s)) z
  have hf := congrFun (congrArg Subtype.val
    (natural E M e L K f (inf_le_left : B ≤ U) (inf_le_inf i le_rfl : T ≤ B)
      (L.localFrame (inf_le_right : B ≤ L.domain a)))) z
  have hg : g z = s.val x := by
    rw [show g = L.localCoeffEquiv (inf_le_right : T ≤ L.domain a) t from rfl,
      LineCocycle.localCoeffEquiv_apply]
    change L.factor (L.indexAt x.val) (L.indexAt x.val) x.val * s.val x = _
    rw [L.self _ _ (L.mem_domain x.val), one_mul]
  change (app E M e L K f i s).val x = _ at hu
  change scalar E M e L K f (Opens.inclusion i x) =
    (app E M e L K f (inf_le_left.trans i : T ≤ U) frame).val z at hf
  change (app E M e L K f (inf_le_left.trans i : T ≤ U) t).val z =
    g z * (app E M e L K f (inf_le_left.trans i : T ≤ U) frame).val z at he
  rw [← hu, ← hf, hg] at he
  exact he.trans (mul_comm _ _)

theorem scalar_mem (f : maps E M e L K U) :
    scalar E M e L K f ∈ (L.homLine K).sectionsOn U := by
  apply LineCocycle.mem_sectionsOn_of_locally
  intro x
  let T := U ⊓ L.domain (L.indexAt x.val)
  let i : T ≤ U := inf_le_left
  let j : T ≤ L.domain (L.indexAt x.val) := inf_le_right
  let s := L.localFrame j
  let v := app E M e L K f i s
  let a := LineCocycle.homOnOfFrame (L.localFrame_ne_zero j) le_rfl v
  refine ⟨T, ⟨x.property,L.mem_domain x.val⟩, i, ?_⟩
  have he : scalar E M e L K f ∘ Opens.inclusion i = a.val := by
    funext y
    apply mul_right_cancel₀ (L.localFrame_ne_zero j y)
    exact (app_apply E M e L K f i s y).symm.trans
      (LineCocycle.homOnOfFrame_mul (L.localFrame_ne_zero j) le_rfl v y).symm
  rw [he]
  exact a.property
end SheafMatch

end ComplexGeometry.ANNSComparison
