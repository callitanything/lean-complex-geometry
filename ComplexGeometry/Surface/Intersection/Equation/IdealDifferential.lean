module

import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.Intersection.Equation.LengthOne
import ComplexGeometry.Surface.Blowup.Chart.AdaptedBlowup
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Differentiating the ideal of two local equations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module PointBlowup

namespace holomorphicGerms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}

variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hf0 : f x = 0) (hg0 : g x = 0)
include hf0 hg0

theorem differential_mem_span_pair {r : M → ℂ} (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x)
    (he : ofFun hr ∈ Ideal.span {ofFun hf,ofFun hg}) (v : E)
    (hv : modelDifferential E ℂ f x v = 0) (hw : modelDifferential E ℂ g x v = 0) :
    modelDifferential E ℂ r x v = 0 := by
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp he
  obtain ⟨p,hp,rfl⟩ := exists_rep a
  obtain ⟨q,hq,rfl⟩ := exists_rep b
  have hu := (ofFun_eq_iff hr ((hp.mul hf).add (hq.mul hg))).mp h.symm
  have h₁ := (hp.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hq.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := ((h₁.add h₂).congr_of_eventuallyEq_abuse hu).mfderiv
  have hd' : modelDifferential E ℂ r x v =
      p x * modelDifferential E ℂ f x v + f x * modelDifferential E ℂ p x v +
      (q x * modelDifferential E ℂ g x v + g x * modelDifferential E ℂ q x v) :=
    congrArg (fun D : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ D v) hd
  rw [hd',hf0,hg0,hv,hw]
  ring

variable [IsManifold 𝓘(ℂ,E) ∞ M]

theorem injective_pair_of_finrank_eq_one (e : E ≃L[ℂ] ℂ × ℂ)
    (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) = 1) :
    Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ g x)) := by
  have hi := (finrank_pair_eq_one_iff (a := ofFun hf) (b := ofFun hg) hf0 hg0).mp h
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hz : modelDifferential E ℂ f x v = 0 := congrArg Prod.fst hv
  have hw : modelDifferential E ℂ g x v = 0 := congrArg Prod.snd hv
  let d := centeredChart e x
  have hd : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ d x :=
    (centeredCoordinates e x).isLocalDiffeomorphAt _ _ _ (mem_centeredChart_source e x)
  have ha (a : ℂ × ℂ →L[ℂ] ℂ) : a (modelDifferential E (ℂ × ℂ) d x v) = 0 := by
    rw [← modelDifferential_linear_comp a hd.contMDiffAt v]
    have hq := (a.contMDiff (n := ∞)).contMDiffAt.comp x hd.contMDiffAt
    apply differential_mem_span_pair hf hg hf0 hg0 hq _ v hz hw
    apply hi
    rw [value_ofFun,comp_apply]
    exact (congrArg a (centeredChart_self e x)).trans (map_zero _)
  have he : Injective (modelDifferential E (ℂ × ℂ) d x) :=
    (hd.mfderivToContinuousLinearEquiv (by simp)).injective
  apply he
  rw [map_zero]
  exact Prod.ext (ha (ContinuousLinearMap.fst ℂ ℂ ℂ)) (ha (ContinuousLinearMap.snd ℂ ℂ ℂ))

end holomorphicGerms

end ComplexGeometry
