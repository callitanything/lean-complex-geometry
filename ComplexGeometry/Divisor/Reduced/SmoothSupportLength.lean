module

import ComplexGeometry.Divisor.Multiplicity.SmoothPower
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
public import Mathlib.Topology.LocallyConstant.Basic
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.Manifold.Embedding.SliceAtlas
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Divisor.Hypersurface.Cartier
import ComplexGeometry.Divisor.Multiplicity.BranchMultiplicity
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Smooth support, locally constant multiplicity and intersection on the intrinsic curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E X : Type} {ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {C S : Set X} {x : X}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {A : LineCocycle E X ν}
  {s : L.sections} {t : K.sections} {w : A.sections} (e : E ≃L[ℂ] ℂ × ℂ)

include e in
theorem isLocallyConstant_multiplicityAt (h : IsSmoothHypersurface ℂ E S)
    (hz : {y | s.val y = 0} ⊆ S) (hd : Dense {y | s.val y ≠ 0}) :
    IsLocallyConstant (fun b : S ↦ (L.multiplicityAt s b.val).toNat) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  have he := (h.isDefiningSection).eventually_multiplicityAt_eq e b.property
    (multiplicityAt_ne_top_of_dense hd b.val) hz
  filter_upwards [continuous_subtypeVal.continuousAt.eventually he] with c hc
  exact congrArg ENat.toNat (hc c.property)

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

include e in
theorem localIntersection_of_smooth_support (h : IsSmoothHypersurface ℂ E (range i))
    (he : Topology.IsEmbedding i) {b : B} (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hz : {y | s.val y = 0} = range i) (hs : L.multiplicityAt s (i b) ≠ ⊤)
    (ht : IsolatedCommonZeroAt s t (i b)) :
    localIntersection s t (i b) = (L.multiplicityAt s (i b)).toNat *
      ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat := by
  have h₀ := h.isDefiningSection
  have h₁ : IsolatedCommonZeroAt (h.canonicalSection) t (i b) := by
    unfold IsolatedCommonZeroAt
    filter_upwards [ht] with y hy hy'
    exact hy (show y ∈ {y | s.val y = 0} from hz.symm ▸ (h₀.zero_iff y).mp hy')
  exact h₀.localIntersection_of_power_germ hi e.toLinearEquiv he hd h₁
    (h₀.exists_power_germ_of_subset e (mem_range_self b) hs hz.subset)

include e in
theorem localIntersection_intrinsic (h : IsSmoothHypersurface ℂ E {y | s.val y = 0})
    (b : {y | s.val y = 0}) (hs : L.multiplicityAt s b.val ≠ ⊤)
    (ht : IsolatedCommonZeroAt s t b.val) :
    letI := h.embeddedAtlas.chartedSpace
    let j := h.embeddedAtlas.contMDiff_val
    localIntersection s t b.val = (L.multiplicityAt s b.val).toNat *
      ((K.pullback j).vanishingOrder (K.pullbackSections j t) b).toNat := by
  let := h.embeddedAtlas.chartedSpace
  let := h.embeddedAtlas.isManifold
  exact localIntersection_of_smooth_support e h.embeddedAtlas.contMDiff_val
    (by rw [Subtype.range_coe]; exact h) Topology.IsEmbedding.subtypeVal
    (h.embeddedAtlas.injective_mfderiv_val b) Subtype.range_coe.symm hs ht

end LineCocycle

end ComplexGeometry
