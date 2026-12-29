module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Columns
public import ComplexGeometry.Sheaf.Module.Tuple.TupleProjection
public import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# Local freeness after changing rings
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
open ComplexGeometry.HolomorphicModule Oka.Transfer
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BaseFrame
variable {r : ℕ} {U : Opens M} (s : Fin r → onOpen N U)

theorem epi (hs : IsFreeTuple s) : Epi (columns E M e N s) := by
  let P := changeBase E M e N
  let R := (coordinateAtlas E M e).scalarSheaf
  let hspan : ∀ (B : Over U) (t : Sec P B.left) (q : M), q ∈ B.left →
      ∃ (T : Over U) (k : T ⟶ B), q ∈ T.left ∧
        Oka.SiteSections.res P k.left t ∈ Submodule.span
          (R.obj.obj (op T.left))
          (Set.range (fun j ↦ Oka.SiteSections.res P T.hom (moved E M e N s j))) := by
    intro B t q hq
    refine ⟨B, 𝟙 B, hq, ?_⟩
    obtain ⟨f, hf⟩ := (hs.restrict B.hom.le).exists_coeff
      (show onOpen N B.left from Oka.SiteSections.res P (Over.Hom.left (𝟙 B)) t)
    have he : (∑ i, (functionsEquiv E M e B.left).symm (f i) •
        Oka.SiteSections.res P B.hom (moved E M e N s i)) =
        Oka.SiteSections.res P (Over.Hom.left (𝟙 B)) t := by
      change (∑ i, functionsEquiv E M e B.left ((functionsEquiv E M e B.left).symm (f i)) •
        HolomorphicModule.restrict N B.hom.le (s i)) = _
      simpa only [RingEquiv.apply_symm_apply] using hf
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  exact (Oka.SiteSections.generatingSections_over_of_locally_span P U (moved E M e N s) hspan).epi

theorem isIso (hs : IsFreeTuple s) : IsIso (columns E M e N s) := by
  let : Epi (columns E M e N s) := epi E M e N s hs
  let : Mono (columns E M e N s) := mono E M e N s hs
  exact isIso_of_mono_of_epi _
end BaseFrame

/-- Every point has a neighbourhood on which a tuple of the specified length is a basis. -/
def HasFrames (r : ℕ) := ∀ x : M, ∃ U : Opens M, x ∈ U ∧
  ∃ s : Fin r → onOpen N U, IsFreeTuple s

/-- Local free tuples give the corresponding rank in ANNS. -/
theorem rankTransport {r : ℕ} (h : HasFrames E M N r) :
    Modules.Rank (X := (coordinateAtlas E M e).object.space.toRingedSpace) (changeBase E M e N) r := by
  classical
  unfold HasFrames at h
  choose U hU s hs using h
  let φ := fun x ↦ BaseFrame.columns E M e N (s x)
  have hi (x : M) : IsIso (φ x) := BaseFrame.isIso E M e N (s x) (hs x)
  let G : (changeBase E M e N).LocalGeneratorsData.{0} := {
    I := M
    X := U
    coversTop := (Opens.coversTop_iff M U).mpr (by
      apply top_unique
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x,hU x⟩)
    generators := fun x ↦ by
      letI : IsIso (φ x) := hi x
      exact (SheafOfModules.free.generatingSections
        (R := (coordinateAtlas E M e).scalarSheaf.over (U x)) (Fin r)).ofEpi (φ x) }
  refine ⟨G,?_,fun _ ↦ ⟨Equiv.refl (Fin r)⟩⟩
  constructor
  intro x
  let : IsIso (φ x) := hi x
  change IsIso ((SheafOfModules.free.generatingSections
    (R := (coordinateAtlas E M e).scalarSheaf.over (U x)) (Fin r)).ofEpi (φ x)).π
  rw [SheafOfModules.GeneratingSections.ofEpi_π,SheafOfModules.free.generatingSections_π]
  erw [Category.id_comp]
  exact hi x

end ComplexGeometry.ANNSComparison
