module

import ComplexGeometry.Torus.Basic
import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Manifold.VectorField.EulerVanishing
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Submersions onto translation quotients and the Euler characteristic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [Nontrivial F]

local instance properSpaceForTranslationSubmersion : ProperSpace F := FiniteDimensional.proper ℂ F

/-- Pull back a constant nonzero form on a positive dimensional translation quotient. -/
theorem eulerChar_eq_zero_of_submersion_to_quotient (d : finrank ℂ E = 2)
    (L : Submodule ℤ F) [DiscreteTopology L] {p : X → AddAction.orbitRel.Quotient L F}
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hs : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p x)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : F)
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℂ hv
  let f := l.toContinuousLinearMap
  have hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ) ∞ f := f.contDiff.contMDiff
  refine eulerChar_eq_zero_of_locally_exact d (fun y ↦ l.comp (modelDifferential E F p y)) ?_ ?_
  · intro x h
    obtain ⟨w,hw⟩ := hs x v
    have h₁ : l (modelDifferential E F p x w) = 0 := DFunLike.congr_fun h w
    change modelDifferential E F p x w = v at hw
    rw [hw,hl] at h₁
    exact one_ne_zero h₁
  · intro x
    have hc := isLocalDiffeomorphAt_chartAt (mem_chart_source F (p x))
    refine ⟨f ∘ (chartAt F (p x) ∘ p),
      (hf _).comp x (hc.contMDiffAt.comp x (hp x)),?_⟩
    filter_upwards [(hp x).continuousAt.preimage_mem_nhds
      ((chartAt F (p x)).open_source.mem_nhds (mem_chart_source F (p x)))] with y hy
    have ht := isLocalDiffeomorphAt_chartAt (show p y ∈ (chartAt F (p x)).source from hy)
    ext w
    change mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (f ∘ (chartAt F (p x) ∘ p)) y w = _
    rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
        ((ht.contMDiffAt.comp y (hp y)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,f.fderiv,mfderiv_comp y (ht.mdifferentiableAt (by simp))
        ((hp y).mdifferentiableAt (by simp)),
      mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,F))
        (show p y ∈ (chartAt F (p x)).source from hy)]
    change f (tangentCoordChange 𝓘(ℂ,F) (p y) (p x) (p y) (modelDifferential E F p y w)) = _
    rw [translationQuotient_coordChange L hy (mem_chart_source F (p y))]
    rfl

end ComplexGeometry
