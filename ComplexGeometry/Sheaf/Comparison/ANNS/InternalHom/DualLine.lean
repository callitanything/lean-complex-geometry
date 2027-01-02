module

public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Evaluation
public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Scalar
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The internal dual of a line bundle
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

theorem scalar_internal (a : (L.homLine K).sectionsOn U) :
    scalar E M e L K (internal E M e L K U a) = a.val := by
  funext x
  let V := U ⊓ L.domain (L.indexAt x.val)
  let j : V ≤ L.domain (L.indexAt x.val) := inf_le_right
  let z : V := ⟨x.val,x.property,L.mem_domain x.val⟩
  change a.val x * (L.localFrame j).val z = a.val x
  rw [LineCocycle.localFrame_apply]
  change a.val x * L.factor (L.indexAt x.val) (L.indexAt x.val) x.val = _
  rw [L.self _ _ (L.mem_domain x.val), mul_one]

theorem bijective (U : Opens M) : Function.Bijective (internal E M e L K U) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact (scalar_internal E M e L K (U := U) a).symm.trans
      ((congrArg (fun f ↦ scalar E M e L K (U := U) f) h).trans
        (scalar_internal E M e L K (U := U) b))
  · intro f
    refine ⟨(⟨scalar E M e L K f,scalar_mem E M e L K f⟩ : (L.homLine K).sectionsOn U),?_⟩
    apply InternalHom.ext
    intro T i s
    apply Subtype.ext
    funext z
    exact (app_apply E M e L K f i s z).symm

/-- Sections of the line of homomorphisms give the internal Hom of the transported line modules. -/
def iso : changeBase E M e (L.homLine K).moduleSheaf ≅
    InternalHom.homSheaf (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e L.moduleSheaf) (changeBase E M e K.moduleSheaf) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ (LinearEquiv.ofBijective (internal E M e L K W.unop)
        (bijective E M e L K W.unop)).toModuleIso)
      (by intro A B j; ext; rfl))

end SheafMatch

end ComplexGeometry.ANNSComparison
