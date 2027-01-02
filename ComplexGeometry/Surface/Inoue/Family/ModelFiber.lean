module

public import ComplexGeometry.Surface.Inoue.Family.Models
import ComplexGeometry.Manifold.Embedding.EmbeddedIdentification
import ComplexGeometry.Surface.Inoue.Map.Equivalence
import ComplexGeometry.Fibration.RegularFiber.RegularFiberOpen
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Surface.Inoue.Period.PullbackFiber

/-!
# The fibers of the two analytic models with their intrinsic complex structure
-/

public section

open Function Set Filter Topology TopologicalSpace
open scoped Topology Manifold ContDiff ComplexGeometry.InouePlus

namespace ComplexGeometry

variable {E F X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [LocallyCompactSpace B]

theorem HasInoueModel.isInoueSurface {π : X → B} (h : HasInoueModel E π)
    (b : B) (A : EmbeddedAtlas F E (π ⁻¹' {b})) :
    letI := A.chartedSpace
    IsInoueSurface F ↥(π ⁻¹' {b}) := by
  let := A.chartedSpace
  let := A.isManifold
  cases h with
  | @product Y _ _ hY e he =>
    let i := fun y : Y ↦ e (y,b)
    have hi : IsEmbedding i := e.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft b)
    have hd : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ i :=
      e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hr : range i = π ⁻¹' {b} := by
      ext x
      obtain ⟨⟨y,t⟩,rfl⟩ := e.surjective x
      change (∃ a, e (a,b) = e (y,t)) ↔ π (e (y,t)) = b
      simp [he, eq_comm]
    refine hY.of_diffeomorph (A.parametrizationEquiv hi hd hr ?_)
    intro y
    exact ⟨Prod.fst ∘ e.symm, (contMDiff_fst.comp e.symm.contMDiff).contMDiffAt,
      Eventually.of_forall fun t ↦ by simp [i]⟩
  | @pullback P g hg e he =>
    obtain ⟨i,_,hi,hd,hr,hr'⟩ := P.exists_fiber hg b
    have hs : range (e ∘ i) = π ⁻¹' {b} := by
      ext x
      obtain ⟨y,rfl⟩ := e.surjective x
      change (∃ a, e (i a) = e y) ↔ π (e y) = b
      rw [he]
      exact (exists_congr fun a ↦ @Injective.eq_iff _ _ e e.injective (i a) y).trans
        (Set.ext_iff.mp hr y)
    refine (P.atParam (g b)).isInoueSurface.of_diffeomorph
      (A.parametrizationEquiv (i := e ∘ i) (e.toHomeomorph.isEmbedding.comp hi.isEmbedding)
        (e.contMDiff.comp hd) hs ?_)
    intro y
    obtain ⟨r,ha,hri⟩ := hr' y
    refine ⟨r ∘ e.symm, ?_, ?_⟩
    · apply ContMDiffAt.comp _ _ (e.symm.contMDiff _)
      simpa only [comp_apply,e.symm_apply_apply] using ha
    filter_upwards [hri] with z hz
    simpa only [comp_apply,e.symm_apply_apply] using hz

theorem HasInoueModelAt.isInoueSurface [IsManifold 𝓘(ℂ,E) ∞ X]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
    (e : E ≃ₗ[ℂ] F × ℂ) {π : X → B} (hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π) {b : B}
    (h : HasInoueModelAt E (⟨π,hπ.continuous⟩ : C(X,B)) b)
    (hb : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)) :
    letI := (regularFiberAtlas e hπ b hb).chartedSpace
    IsInoueSurface F ↥(π ⁻¹' {b}) := by
  obtain ⟨U,hu,hU⟩ := h
  let c : U := ⟨b,hu⟩
  let := (regularFiberAtlas e hπ b hb).chartedSpace
  let := (regularFiberAtlas e hπ b hb).isManifold
  let := (tubeFiberAtlas e hπ c hb).chartedSpace
  have := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  change HasInoueModel E (tubeProjection hπ.continuous U) at hU
  exact (hU.isInoueSurface c (tubeFiberAtlas e hπ c hb)).of_diffeomorph
    (regularFiberOpenEquiv e hπ c hb).symm

end ComplexGeometry
