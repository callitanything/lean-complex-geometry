module

public import ComplexGeometry.Surface.Inoue.Period.Submersion
public import ComplexGeometry.Surface.Inoue.Family.GermPeriod

/-!
# The affine atlas on the inverse image of a regular open set

All fibre hypotheses refer to the original level sets. The atlas is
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
structure HasInoueFibresOn : Prop where
  regular : ∀ b ∈ V, ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)
  inoue : ∀ b (hb : b ∈ V), letI := (regularFibreAtlas e hp b (regular b hb)).chartedSpace
                           IsInoueSurface F (π ⁻¹' {b})

namespace HasInoueFibresOn

variable {e hp V} (h : HasInoueFibresOn e hp V)
include h

theorem submersion (y : fibreTube hp.continuous V) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (tubeProjection hp.continuous V) y) :=
  surjective_mfderiv_tubeProjection hp y (h.regular _ y.property y.val rfl)

theorem tube : HasInoueFibres e (contMDiff_tubeProjection hp V) h.submersion := by
  intro c
  let := (regularFibreAtlas e hp c.val (h.regular c.val c.property)).chartedSpace
  let := (tubeFibreAtlas e hp c (h.regular c.val c.property)).chartedSpace
  let := (tubeFibreAtlas e hp c (h.regular c.val c.property)).isManifold
  have hh := (h.inoue c.val c.property).of_diffeomorph
    (regularFibreOpenEquiv e hp c (h.regular c.val c.property))
  exact hh

theorem isConnected (b : B) (hb : b ∈ V) : IsConnected (π ⁻¹' {b}) := by
  let := (regularFibreAtlas e hp b (h.regular b hb)).chartedSpace
  exact isConnected_iff_connectedSpace.mpr (h.inoue b hb).surface.connected

variable [T2Space M] [T2Space B]

theorem exists_upperAtlas :
    ∃ W : UpperAtlas 𝓘(ℂ,E) (fibreTube hp.continuous V), ∀ b : V,
      letI := (regularFibreAtlas e hp b.val (h.regular _ b.property)).chartedSpace
      ∀ i x, fibreToTube hp b x ∈ W.domain i → IsInoueGerm F (W.w i ∘ fibreToTube hp b) x := by
  obtain ⟨W,hW⟩ := h.tube.exists_upperAtlas
  refine ⟨W,?_⟩
  intro b
  let := (regularFibreAtlas e hp b.val (h.regular _ b.property)).chartedSpace
  let := (tubeFibreAtlas e hp b (h.regular _ b.property)).chartedSpace
  intro i x hx
  let d := regularFibreOpenEquiv e hp b (h.regular _ b.property)
  have hg : IsInoueGerm F (W.w i ∘ Subtype.val) (d x) :=
    (hW i _ hx).germ (tubeProjection_fibreToTube hp b x)
  have he := hg.comp d
  exact he

theorem exists_upperAtlas_positive [PathConnectedSpace (fibreTube hp.continuous V)] :
    ∃ W : UpperAtlas 𝓘(ℂ,E) (fibreTube hp.continuous V), ∀ b : V,
      ∃ a : FirstHomology (π ⁻¹' {b.val}), 0 < W.logPeriod
        (FirstHomology.map (⟨fibreToTube hp b, (isEmbedding_fibreToTube hp b).continuous⟩ :
          C(π ⁻¹' {b.val},fibreTube hp.continuous V)) a) := by
  obtain ⟨W,hW⟩ := h.exists_upperAtlas
  refine ⟨W,fun b ↦ ?_⟩
  let := (regularFibreAtlas e hp b.val (h.regular _ b.property)).chartedSpace
  exact W.exists_positive_of_inoue _ (h.inoue _ b.property) (hW b)

end HasInoueFibresOn

end ComplexGeometry
