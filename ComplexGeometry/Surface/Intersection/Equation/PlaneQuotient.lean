module

import ComplexGeometry.Surface.Intersection.Equation.LengthOne
import ComplexGeometry.Manifold.Germ.RegularGerm
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The coordinate axes have intersection length one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace holomorphicGerms

open Module

theorem plane_axes_generate {u : ℂ × ℂ → ℂ}
    (h : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ u 0) (hu : u 0 = 0) :
    ofFun h ∈ Ideal.span
      {ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst),
       ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)} := by
  let F := ContinuousLinearMap.fst ℂ ℂ ℂ
  let G := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hf : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ F 0 := F.contMDiff.contMDiffAt
  have hg : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ G 0 := G.contMDiff.contMDiffAt
  have df : Surjective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) F 0) := by
    rw [mfderiv_eq_fderiv,F.fderiv]
    exact fun z ↦ ⟨(z,0),rfl⟩
  have dg : Surjective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) G 0) := by
    rw [mfderiv_eq_fderiv,G.fderiv]
    exact fun z ↦ ⟨(0,z),rfl⟩
  let r (z : ℂ × ℂ) := u (0,z.2)
  have hr : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ r 0 :=
    h.comp (f := fun z : ℂ × ℂ ↦ ((0 : ℂ),z.2)) 0 (contMDiffAt_const.prodMk_space hg)
  let e := LinearEquiv.refl ℂ (ℂ × ℂ)
  obtain ⟨a,ha,he⟩ := exists_factor_of_regular_germ e hf rfl df (h.sub hr)
    (Eventually.of_forall fun z hz ↦ by
      change z.1 = 0 at hz
      change u z - u (0,z.2) = 0
      rw [sub_eq_zero,← hz,Prod.mk.eta])
  obtain ⟨b,hb,he'⟩ := exists_factor_of_regular_germ e hg rfl dg hr
    (Eventually.of_forall fun z hz ↦ by
      change z.2 = 0 at hz
      change u (0,z.2) = 0
      rw [hz]
      exact hu)
  refine Ideal.mem_span_pair.mpr ⟨ofFun ha,ofFun hb,?_⟩
  apply (ofFun_eq_iff ((ha.mul hf).add (hb.mul hg)) h).mpr
  filter_upwards [he,he'] with z hz ht
  change a z * F z + b z * G z = u z
  change u z - r z = a z * F z at hz
  rw [← hz,← ht,sub_add_cancel]

theorem finrank_plane_axes (x : ℂ × ℂ) (hx : x = 0) :
    finrank ℂ (↥(holomorphicGerms (ℂ × ℂ) x) ⧸ Ideal.span
      {ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst),
       ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)}) = 1 := by
  subst x
  apply (finrank_pair_eq_one_iff rfl rfl).mpr
  intro u hu
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  exact plane_axes_generate hf hu

end holomorphicGerms

end ComplexGeometry
