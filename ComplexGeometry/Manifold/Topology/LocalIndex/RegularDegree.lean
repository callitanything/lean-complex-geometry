module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Geometry.Manifold.Sard.Meagre
public import ComplexGeometry.Fibration.RegularValue.ComplexSard
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Positivity of degree near a holomorphic regular point
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

theorem dense_noncritical (g : E → E) :
    Dense {y | ∀ z, g z = y → AnalyticAt ℂ g z → Bijective (fderiv ℂ g z)} := by
  let := FiniteDimensional.proper ℂ E
  let := FiniteDimensional.trans ℝ ℂ E
  let S := {z | AnalyticAt ℂ g z ∧ ¬ Bijective (fderiv ℂ g z)}
  have hmeas : IsMeagre (g '' S) := by
    apply isMeagre_image_of_not_isRegularPoint (I := 𝓘(ℝ,E)) (J := 𝓘(ℝ,E))
    · intro z hz
      exact contMDiffAt_iff_contDiffAt.mpr (hz.1.contDiffAt.restrict_scalars ℝ)
    · intro z hz h
      have hs := isRegularPoint_iff.mp h
      rw [mfderiv_eq_fderiv] at hs
      change Surjective (fderiv ℝ g z) at hs
      rw [(hz.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv] at hs
      exact hz.2 ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℂ g z).toLinearMap)).mpr hs, hs⟩
  refine (dense_of_mem_residual hmeas).mono ?_
  intro y hy z he hz
  exact of_not_not fun hn ↦ hy ⟨z, ⟨hz, hn⟩, he⟩

theorem degree_pos_near (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    {g : C(E,E)} (hg : IsProperMap g) {x : E} (hx : AnalyticAt ℂ g x)
    (hi : Bijective (fderiv ℂ g x)) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ z, ‖g z - g x‖ < δ → AnalyticAt ℂ g z) :
    0 < o.degree o hE g := by
  let := FiniteDimensional.completeSpace ℂ E
  let A := (LinearEquiv.ofBijective (fderiv ℂ g x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt g (A : E →L[ℂ] E) x := hx.hasStrictFDerivAt
  have hU : range g ∩ ball (g x) δ ∈ 𝓝 (g x) := by
    refine inter_mem ?_ (ball_mem_nhds _ hδ)
    rw [← hd.map_nhds_eq_of_equiv]
    exact range_mem_map
  obtain ⟨y, hy, hy'⟩ := (dense_noncritical g).exists_mem_open
    isOpen_interior ⟨_, mem_interior_iff_mem_nhds.mpr hU⟩
  obtain ⟨⟨z, hz⟩, hb⟩ := interior_subset hy'
  have ha' : ∀ w ∈ g ⁻¹' {y}, AnalyticAt ℂ g w := by
    intro w hw
    apply ha
    change g w = y at hw
    rwa [hw, ← dist_eq_norm, ← mem_ball]
  have hd' : ∀ w ∈ g ⁻¹' {y}, HasFDerivAt g (fderiv ℂ g w) w :=
    fun w hw ↦ (ha' w hw).differentiableAt.hasFDerivAt
  have hj : ∀ w ∈ g ⁻¹' {y}, Bijective (fderiv ℂ g w) := fun w hw ↦ hy w hw (ha' w hw)
  have hfin : (g ⁻¹' {y}).Finite := by
    apply (hg.isCompact_preimage isCompact_singleton).finite_of_hasFDerivAt hd'
    intro w hw
    let e := (LinearEquiv.ofBijective (fderiv ℂ g w).toLinearMap (hj w hw)).toContinuousLinearEquiv
    exact ⟨_, e.antilipschitzWith⟩
  rw [o.degree_eq_ncard_of_hasFDerivAt hE hg hd' (fun w hw ↦ (hj w hw).1)]
  exact_mod_cast (ncard_pos hfin).mpr ⟨z, hz⟩

end ComplexGeometry.SurfaceIndex
