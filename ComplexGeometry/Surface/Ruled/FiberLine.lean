module

import ComplexGeometry.Manifold.Embedding.EmbeddingLift
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.Curve.Degree.Basic

/-!
# Comparing lines on a parametrized rational fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}

variable (e : E ≃ₗ[ℂ] ℂ × ℂ) {b : B}
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {i : RiemannSphere → M} (hi : IsEmbeddedRationalCurve E i)
  (hf : range i = p ⁻¹' {b})

include hf in
theorem isTrivialOnRegularFiber_of_parametrization
    (ht : (L.pullback hi.holomorphic).IsTrivial) :
    L.IsTrivialOnRegularFiber e hp b hd := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  obtain ⟨g,⟨hg,he⟩,_⟩ := existsUnique_lift_of_embedding hi.holomorphic hi.embedding
    hi.immersion A.contMDiff_val (by rw [hf]; exact Subtype.range_val.subset)
  have hj : ((L.pullback hi.holomorphic).pullback hg).IsTrivial := by
    obtain ⟨s,hs⟩ := ht
    exact ⟨(L.pullback hi.holomorphic).pullbackSections hg s, fun y ↦ hs (g y)⟩
  change (L.pullback A.contMDiff_val).IsTrivial
  rw [pullback_comp] at hj
  exact (show L.pullback (hi.holomorphic.comp hg) = L.pullback A.contMDiff_val by
    congr 1) ▸ hj

include hf in
theorem isTrivialOnRegularFiber_homLine_of_degree_eq
    (hl : (L.pullback hi.holomorphic).degree = (K.pullback hi.holomorphic).degree) :
    (L.homLine K).IsTrivialOnRegularFiber e hp b hd := by
  apply isTrivialOnRegularFiber_of_parametrization hp e hd hi hf
  apply (RiemannSphere.isTrivial_iff_degree_eq_zero _).mpr
  rw [homLine,pullback_tensor,pullback_power,degree_tensor,degree_power,hl,neg_one_mul,
    neg_add_cancel]

end ComplexGeometry.LineCocycle
