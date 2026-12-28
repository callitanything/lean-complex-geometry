module

public import ComplexGeometry.Manifold.FibreBundle.BundleChart
public import ComplexGeometry.Fibration.RegularFibre.RegularFibreOpen

/-!
# Comparing the model fibre of a holomorphic bundle with a level set
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E D W G F X B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace F] [ChartedSpace W F]
  {π : X → B} {b : B} {i : F → X}

/-- A fibre coordinate is biholomorphic to the actual fibre in any
embedded complex atlas, including the one furnished by a regular value. -/
def IsHolomorphicFibreCoordinate.atlasEquiv (h : IsHolomorphicFibreCoordinate E W π b i)
    (A : EmbeddedAtlas G E (π ⁻¹' {b})) :
    letI := A.chartedSpace
    F ≃ₘ⟮𝓘(ℂ,W),𝓘(ℂ,G)⟯ ↥(π ⁻¹' {b}) := by
  letI := A.chartedSpace
  let k := h.2.2.choose
  have hk : LeftInverse k i := h.2.2.choose_spec.1
  let e : F ≃ ↥(π ⁻¹' {b}) :=
    { toFun z := ⟨i z,h.2.1 z⟩
      invFun y := k y.val
      left_inv := hk
      right_inv y := Subtype.ext (h.2.2.choose_spec.2 y.val y.property).1 }
  exact ⟨e, A.contMDiff_iff.mpr h.1, fun y ↦
    (h.2.2.choose_spec.2 y.val y.property).2.comp y (A.contMDiff_val y)⟩

theorem IsHolomorphicFibreCoordinate.atlasEquiv_val
    (h : IsHolomorphicFibreCoordinate E W π b i)
    (A : EmbeddedAtlas G E (π ⁻¹' {b})) (z : F) : (h.atlasEquiv A z).val = i z := rfl

variable [TopologicalSpace B] [ChartedSpace D B]

theorem IsHolomorphicFibreBundle.exists_atlasEquiv (h : IsHolomorphicFibreBundle E D W F π)
    (A : EmbeddedAtlas G E (π ⁻¹' {b})) :
    letI := A.chartedSpace
    Nonempty (F ≃ₘ⟮𝓘(ℂ,W),𝓘(ℂ,G)⟯ ↥(π ⁻¹' {b})) := by
  obtain ⟨_,hb,⟨t⟩⟩ := h.exists_chart b
  exact ⟨(t.coordinate hb).atlasEquiv A⟩

variable [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ, D) ∞ B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [FiniteDimensional ℂ G]

theorem IsHolomorphicFibreBundle.exists_regularFibreEquiv {U : Opens B}
    (e : E ≃ₗ[ℂ] G × D) (hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ π)
    (h : IsHolomorphicFibreBundle E D W F (tubeProjection hπ.continuous U))
    (hb : b ∈ U) (hreg : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) π x)) :
    letI := (regularFibreAtlas e hπ b hreg).chartedSpace
    Nonempty (F ≃ₘ⟮𝓘(ℂ,W),𝓘(ℂ,G)⟯ ↥(π ⁻¹' {b})) := by
  let c : U := ⟨b,hb⟩
  let := (regularFibreAtlas e hπ b hreg).chartedSpace
  let := (tubeFibreAtlas e hπ c hreg).chartedSpace
  obtain ⟨d⟩ := h.exists_atlasEquiv (tubeFibreAtlas e hπ c hreg)
  exact ⟨d.trans (regularFibreOpenEquiv e hπ c hreg).symm⟩

end ComplexGeometry
