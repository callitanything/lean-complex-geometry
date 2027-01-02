module

import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Holomorphic maps over an open subset of the base

The fiber keeps its own complex charts. Compare both differentials
by composing with the open inclusions.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) {U : Opens B}

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem contMDiff_tubeProjection (U : Opens B) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ (tubeProjection hp.continuous U) := by
  apply (ContMDiff.subtypeVal_comp_iff U _).mp
  exact hp.comp contMDiff_subtypeVal

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem surjective_mfderiv_tubeProjection (x : fiberTube hp.continuous U)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x.val)) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) (tubeProjection hp.continuous U) x) := by
  let es := (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) (fiberTube hp.continuous U) x).mfderivToContinuousLinearEquiv (by simp)
  let et := (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := D) U (tubeProjection hp.continuous U x)).mfderivToContinuousLinearEquiv (by simp)
  have heq : (mfderiv 𝓘(ℂ, D) 𝓘(ℂ, D) (Subtype.val : U → B) (tubeProjection hp.continuous U x)).comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) (tubeProjection hp.continuous U) x) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x.val).comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : fiberTube hp.continuous U → M) x) := by
    rw [← mfderiv_comp x
      ((isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := D) U
        (tubeProjection hp.continuous U x)).mdifferentiableAt (by simp))
      ((contMDiff_tubeProjection hp U x).mdifferentiableAt (by simp)),
      ← mfderiv_comp x ((hp x.val).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E)
          (fiberTube hp.continuous U) x).mdifferentiableAt (by simp))]
    rfl
  intro y
  obtain ⟨v, hv⟩ := hd (et y)
  refine ⟨es.symm v, ?_⟩
  apply et.injective
  have hh := congrArg (fun L : E →L[ℂ] D ↦ L (es.symm v)) heq
  change et (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) (tubeProjection hp.continuous U) x (es.symm v)) =
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x.val (es (es.symm v)) at hh
  rw [es.apply_symm_apply, hv] at hh
  exact hh

/-- Map the original level set to the preimage of an open containing the value. -/
def fiberToTube (b : U) (x : ↥(p ⁻¹' {b.val})) : fiberTube hp.continuous U :=
  ⟨x.val, by
    change p x.val ∈ U
    rw [x.property]
    exact b.property
  ⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem tubeProjection_fiberToTube (b : U) (x : ↥(p ⁻¹' {b.val})) :
    tubeProjection hp.continuous U (fiberToTube hp b x) = b := by
  apply Subtype.ext
  exact x.property

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem isEmbedding_fiberToTube (b : U) : Topology.IsEmbedding (fiberToTube hp b) := by
  exact Topology.IsEmbedding.subtypeVal.codRestrict _ _

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem range_fiberToTube (b : U) :
    range (fiberToTube hp b) = tubeProjection hp.continuous U ⁻¹' {b} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact tubeProjection_fiberToTube hp b y
  · intro hx
    have hx' : p x.val = b.val := congrArg Subtype.val hx
    exact ⟨⟨x.val, hx'⟩, Subtype.ext rfl⟩

variable (b : U)

variable [ChartedSpace F ↥(p ⁻¹' {b.val})] [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b.val})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → M))

include hi

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B]
  [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b.val})] in
theorem contMDiff_fiberToTube :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fiberToTube hp b) := by
  apply (ContMDiff.subtypeVal_comp_iff (fiberTube hp.continuous U) _).mp
  exact hi

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B]
  [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b.val})] in
theorem injective_mfderiv_fiberToTube (x : ↥(p ⁻¹' {b.val}))
    (hd : Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : ↥(p ⁻¹' {b.val}) → M) x)) :
    Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (fiberToTube hp b) x) := by
  have hcomp := mfderiv_comp x
    ((isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) (fiberTube hp.continuous U)
      (fiberToTube hp b x)).mdifferentiableAt (by simp))
    ((contMDiff_fiberToTube hp b hi x).mdifferentiableAt (by simp))
  intro v w hvw
  apply hd
  have he := congrArg (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E)
    (Subtype.val : fiberTube hp.continuous U → M) (fiberToTube hp b x)) hvw
  change (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E)
    ((Subtype.val : fiberTube hp.continuous U → M) ∘ fiberToTube hp b) x) v =
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E)
    ((Subtype.val : fiberTube hp.continuous U → M) ∘ fiberToTube hp b) x) w
  rw [hcomp]
  exact he

end ComplexGeometry
