module

import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceGerm
import ComplexGeometry.AnalyticSet.Equation.ReducedEquationComap
import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import ComplexGeometry.Surface.Normalization.Local.PuncturedSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Shrinking a hypersurface germ to exclude other singularities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem IsAnalyticHypersurface.comap_localDiffeomorph {Y F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
    {p : Y → X} (ha : IsAnalyticHypersurface E S)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ p) : IsAnalyticHypersurface F (p ⁻¹' S) := by
  intro y
  obtain ⟨u,hu,hn,hz⟩ := ha (p y)
  refine ⟨_,hu.comp y (hp y).contMDiffAt,?_,(hp y).contMDiffAt.continuousAt.eventually hz⟩
  exact fun h ↦ hn ((eventually_iff_of_localDiffeomorphAt (hp y) (fun z ↦ ¬u z ≠ 0)).mpr h)

theorem exists_isolated_hypersurface_neighborhood (d : finrank ℂ E = 2)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    ∃ U : Opens X, x ∈ U ∧ T2Space U ∧
      IsAnalyticHypersurface E ((Subtype.val : U → X) ⁻¹' S) ∧
      ∀ y : U, y.val ≠ x → y.val ∈ S →
        IsHolomorphicSliceAt ℂ ℂ E ((Subtype.val : U → X) ⁻¹' S) y := by
  obtain ⟨V,hx,hV,ha⟩ := exists_hypersurface_neighborhood hf hn hs
  let b : V := ⟨x,hx⟩
  have h := ha.eventually_slice_surface d b
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨W,hW,ho,hb⟩ := mem_nhds_iff.mp h
  let U : Opens X := ⟨Subtype.val '' W,V.isOpen.isOpenMap_subtypeVal _ ho⟩
  have hj : U ≤ V := image_subset_iff.mpr fun y _ ↦ y.property
  have he := isLocalDiffeomorph_inclusion (E := E) (𝕜 := ℂ) hj
  have hi : Topology.IsOpenEmbedding (Opens.inclusion hj) :=
    (V.isOpenEmbedding'.of_comp_iff _).mp U.isOpenEmbedding'
  refine ⟨U,⟨b,hb,rfl⟩,hi.isEmbedding.t2Space,ha.comap_localDiffeomorph he,?_⟩
  intro y hy hm
  have hc : Opens.inclusion hj y ∈ W := by
    obtain ⟨a,ha,hay⟩ := y.property
    exact (show a = Opens.inclusion hj y from Subtype.ext hay) ▸ ha
  have hh := hW hc (show Opens.inclusion hj y ≠ b from
    fun h ↦ hy (congrArg Subtype.val h)) hm
  exact hh.comap (he y) (Eventually.of_forall fun _ ↦ Iff.rfl)

end ComplexGeometry
