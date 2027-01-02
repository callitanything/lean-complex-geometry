module

import ComplexGeometry.Surface.Ruled.ThreeSections
import ComplexGeometry.Manifold.Submersion.DisjointSections
import ComplexGeometry.Surface.Ruled.RestrictFibers
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Holomorphic products over connected neighborhoods of rational fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable [T2Space M] [T2Space B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})

include hp hpr hd hf in
theorem exists_rational_fiberTube_product (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B) :
    ∃ U : Opens B, b ∈ U ∧ IsConnected (U : Set B) ∧
      ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) (fiberTube hp.continuous U)
          (U × RiemannSphere) ∞,
        ∀ x, (d x).1 = tubeProjection hp.continuous U x := by
  have hc (c) : IsConnected (p ⁻¹' {c}) := by
    obtain ⟨i,hi,hr⟩ := hf c
    rw [← hr]
    exact isConnected_range hi.holomorphic.continuous
  obtain ⟨i,hi,hr⟩ := hf b
  let a := Infinite.natEmbedding RiemannSphere
  let x : Fin 3 → M := fun j ↦ i (a j.val)
  have hx : Injective x :=
    hi.embedding.injective.comp (a.injective.comp Fin.val_injective)
  have he (j) : p (x j) = b := hr.le (mem_range_self _)
  obtain ⟨U,hb,hcU,g,hg,hs,_,hin⟩ :=
    exists_disjoint_sections_of_regular_points hp e hx he (fun j ↦ hd (x j))
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    connectedSpace_fiberTube hp.continuous hpr hc hcU
  let : Nonempty U := ⟨⟨b,hb⟩⟩
  let : Infinite U := infinite_curve U
  let : Nontrivial U := inferInstance
  have hD (z : fiberTube hp.continuous U) :=
    surjective_mfderiv_tubeProjection hp z (hd z.val)
  obtain ⟨d,hfst,_,_⟩ := exists_rational_product_of_three_sections
    (contMDiff_tubeProjection hp U) (hg 0) (hs 0) (hg 1) (hs 1) (hg 2) (hs 2)
    (isProperMap_tubeProjection hp.continuous hpr U) hD (rational_fibers_tubeProjection hp hf U)
    (fun z ↦ (hin z).ne (by decide : (0 : Fin 3) ≠ 1))
    (fun z ↦ (hin z).ne (by decide : (0 : Fin 3) ≠ 2))
    (fun z ↦ (hin z).ne (by decide : (1 : Fin 3) ≠ 2)) e
  exact ⟨U,hb,hcU,d,hfst⟩

end ComplexGeometry
