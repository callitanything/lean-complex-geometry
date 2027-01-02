module

import ComplexGeometry.Surface.Inoue.Period.Submersion
import ComplexGeometry.Surface.Inoue.Family.GermPeriod
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod
public import ComplexGeometry.Surface.Inoue.Family.OpenBranch
import ComplexGeometry.Fibration.RegularFiber.RegularFiberOpen
import ComplexGeometry.Surface.Inoue.Map.Equivalence

/-!
# The affine atlas on the inverse image of a regular open set

All fiber hypotheses refer to the original level sets. The atlas is
compatible with every presentation of each of them.
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π)
  (V : Opens B)

/-- Every point over the open set is regular and every level set
there is an Inoue surface with its induced complex structure. -/
structure HasInoueFibersOn : Prop where
  regular : ∀ b ∈ V, ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)
  inoue : ∀ b (hb : b ∈ V), letI := (regularFiberAtlas e hp b (regular b hb)).chartedSpace
                           IsInoueSurface F (π ⁻¹' {b})

namespace HasInoueFibersOn

variable {e hp V} (h : HasInoueFibersOn e hp V)
include h

theorem submersion (y : fiberTube hp.continuous V) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (tubeProjection hp.continuous V) y) :=
  surjective_mfderiv_tubeProjection hp y (h.regular _ y.property y.val rfl)

theorem tube : HasInoueFibers e (contMDiff_tubeProjection hp V) h.submersion := by
  intro c
  let := (regularFiberAtlas e hp c.val (h.regular c.val c.property)).chartedSpace
  let := (tubeFiberAtlas e hp c (h.regular c.val c.property)).chartedSpace
  let := (tubeFiberAtlas e hp c (h.regular c.val c.property)).isManifold
  have hh := (h.inoue c.val c.property).of_diffeomorph
    (regularFiberOpenEquiv e hp c (h.regular c.val c.property))
  exact hh

theorem isConnected (b : B) (hb : b ∈ V) : IsConnected (π ⁻¹' {b}) := by
  let := (regularFiberAtlas e hp b (h.regular b hb)).chartedSpace
  exact isConnected_iff_connectedSpace.mpr (h.inoue b hb).surface.connected

variable [T2Space M] [T2Space B]

theorem exists_upperAtlas :
    ∃ W : UpperAtlas 𝓘(ℂ,E) (fiberTube hp.continuous V), ∀ b : V,
      letI := (regularFiberAtlas e hp b.val (h.regular _ b.property)).chartedSpace
      ∀ i x, fiberToTube hp b x ∈ W.domain i → IsInoueGerm F (W.w i ∘ fiberToTube hp b) x := by
  obtain ⟨W,hW⟩ := h.tube.exists_upperAtlas
  refine ⟨W,?_⟩
  intro b
  let := (regularFiberAtlas e hp b.val (h.regular _ b.property)).chartedSpace
  let := (tubeFiberAtlas e hp b (h.regular _ b.property)).chartedSpace
  intro i x hx
  let d := regularFiberOpenEquiv e hp b (h.regular _ b.property)
  have hg : IsInoueGerm F (W.w i ∘ Subtype.val) (d x) :=
    (hW i _ hx).germ (tubeProjection_fiberToTube hp b x)
  have he := hg.comp d
  exact he

theorem exists_upperAtlas_positive [PathConnectedSpace (fiberTube hp.continuous V)] :
    ∃ W : UpperAtlas 𝓘(ℂ,E) (fiberTube hp.continuous V), ∀ b : V,
      ∃ a : FirstHomology (π ⁻¹' {b.val}), 0 < W.logPeriod
        (FirstHomology.map (⟨fiberToTube hp b, (isEmbedding_fiberToTube hp b).continuous⟩ :
          C(π ⁻¹' {b.val},fiberTube hp.continuous V)) a) := by
  obtain ⟨W,hW⟩ := h.exists_upperAtlas
  refine ⟨W,fun b ↦ ?_⟩
  let := (regularFiberAtlas e hp b.val (h.regular _ b.property)).chartedSpace
  exact W.exists_positive_of_inoue _ (h.inoue _ b.property) (hW b)

end HasInoueFibersOn

end ComplexGeometry
