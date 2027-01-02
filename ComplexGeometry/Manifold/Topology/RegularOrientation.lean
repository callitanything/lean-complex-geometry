module

import ComplexGeometry.Topology.Orientation.Product.OrientationTest
import ComplexGeometry.AnalyticSet.Regular.RegularCoordinateMap
public import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Surface.Orientation.Coordinates

/-!
# Holomorphic maps taking a regular singleton fiber to its local orientation
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory AlgebraicTopology Module Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold

universe u v w

namespace ComplexGeometry.Singular

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))

theorem map_complexOrientation_of_regular {x : X}
    (h : f ⁻¹' {f x} ⊆ {x}) (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f (S := {x}) (T := {f x}) h 4
      (complexFundamentalOrientation X (r := 1) hE x).val =
        (complexFundamentalOrientation Y (r := 1) hF (f x)).val := by
  let e : F ≃L[ℂ] ℂ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,hF])
  let φ := planeChart e (f x)
  let U := (chartAt E x).source ∩ f ⁻¹' φ.source
  have hU : IsOpen U := (chartAt E x).open_source.inter (φ.open_source.preimage f.continuous)
  have hy : f x ∈ φ.source := mem_planeChart e _
  have hx : x ∈ U := ⟨mem_chart_source E x,hy⟩
  let g : C(U,φ.source) := ⟨fun u ↦ ⟨f u,u.property.2⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let σ : C(φ.source,ℂ × ℂ) := ⟨fun y ↦ φ y - φ (f x),
    φ.continuousOn.domRestrict.sub continuous_const⟩
  have hσ : IsOpenEmbedding σ := (Homeomorph.subRight (φ (f x))).isOpenEmbedding.comp
    φ.isOpenEmbedding_restrict
  have hz : σ ⟨f x,hy⟩ = 0 := sub_self _
  have h0 : σ.comp g ⟨x,hx⟩ = 0 := hz
  have hcomp : σ.comp g ⁻¹' {0} ⊆ {⟨x,hx⟩} := by
    intro u hu
    have he : g u = ⟨f x,hy⟩ := hσ.injective ((show σ (g u) = 0 from hu).trans hz.symm)
    exact Subtype.ext (h (show f u = f x from congrArg Subtype.val he))
  refine map_orientation_of_test f h hU φ.open_source hx hy g (fun _ ↦ rfl) σ hσ hz
    (φ.preimage_sub_zero_subset hy) hcomp _ _ ?_
  obtain ⟨A,hA,ha⟩ := hasFDerivAt_chart_of_bijective hf hd e
  refine Eq.trans ?_ (planeChart_localOrientation hF e (f x)).symm
  refine surface_localOrientation hE hU hx inter_subset_left (σ.comp g) hcomp h0 ?_ hA ha
  intro u
  rw [(chartAt E x).left_inv u.property.1]
  rfl

end ComplexGeometry.Singular
