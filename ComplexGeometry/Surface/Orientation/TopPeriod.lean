module

import ComplexGeometry.Surface.Orientation.CollapseForm
public import ComplexGeometry.Surface.Orientation.FundamentalClass
import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPullback
import ComplexGeometry.Manifold.OneForm.Cohomology.TopIntegral
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
public import TauCeti.Geometry.Sphere.Connected
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Surface.Period.Pointwise.Volume
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.RingTheory.PicardGroup

/-!
# Integrals of four-forms and periods on the fundamental class

On a compact connected complex surface the period of a closed four-form on the fundamental class
is a multiple of its integral. The factor does not depend on the surface.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.SphereCollapse
open TauCeti TopologicalSpace Filter Set Metric Module Singular Topology SurfaceAnalysis.Pointwise
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (hF : finrank ℂ F = 2)

attribute [local instance] realInner

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (hE : finrank ℂ E = 2)

include hF hE in
/-- Every point is the center of a holomorphic coordinate. -/
private theorem exists_isCoordinate (x : X) :
    ∃ e : OpenPartialHomeomorph X F, IsCoordinate (E := E) e ∧ x ∈ e.source ∧ e x = 0 := by
  let L : E ≃L[ℂ] F := ContinuousLinearEquiv.ofFinrankEq (hE.trans hF.symm)
  let φ := chartAt E x
  have ht : L '' φ.target ∈ 𝓝 (L (φ x)) :=
    (L.toHomeomorph.isOpenMap _ φ.open_target).mem_nhds
      (mem_image_of_mem L (φ.map_source (mem_chart_source E x)))
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hc : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
  let c : ℂˣ := Units.mk0 _ hc
  let A : E ≃ₜ F := (L.toHomeomorph.trans (Homeomorph.subRight (L (φ x)))).trans
    (Homeomorph.smul c⁻¹)
  have hA (v : E) : A v = (c⁻¹ : ℂˣ) • (L v - L (φ x)) := rfl
  have hA' (w : F) : A.symm w = L.symm (c • w + L (φ x)) := by
    apply A.injective
    rw [A.apply_symm_apply, hA, L.apply_symm_apply, add_sub_cancel_right, inv_smul_smul]
  have hAs : ContDiff ℂ ∞ A := by
    change ContDiff ℂ ∞ fun v ↦ (c⁻¹ : ℂˣ) • (L v - L (φ x))
    exact (L.contDiff.sub contDiff_const).const_smul _
  have hAs' : ContDiff ℂ ∞ A.symm := by
    rw [show ⇑A.symm = fun w ↦ L.symm (c • w + L (φ x)) from funext hA']
    exact L.symm.contDiff.comp ((contDiff_id.const_smul c).add contDiff_const)
  refine ⟨φ.trans A.toOpenPartialHomeomorph, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hAs.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).mono fun y hy ↦ hy.1)
  · refine (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).comp hAs'.contMDiff.contMDiffOn ?_
    intro w hw
    exact hw.2
  · intro w hw
    refine ⟨trivial, ?_⟩
    change A.symm w ∈ φ.target
    obtain ⟨v, hv, hvw⟩ := hb (show c • w + L (φ x) ∈ closedBall (L (φ x)) r by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      change ‖((r / 2 : ℝ) : ℂ) • w‖ ≤ r
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      have : ‖w‖ ≤ 2 := by simpa using hw
      nlinarith)
    rw [hA', ← hvw, L.symm_apply_apply]
    exact hv
  · exact ⟨mem_chart_source E x, trivial⟩
  · change A (φ x) = 0
    rw [hA, sub_self, smul_zero]

variable [T2Space X] [CompactSpace X]

/-- The model for the coordinates. -/
private abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

private theorem finrank_plane : finrank ℂ Plane = 2 := by simp

private instance fact_finrank : Fact (finrank ℝ (WithLp 2 (Plane × ℝ)) = 4 + 1) := ⟨by
  have h₁ : finrank ℝ Plane = 4 := by
    rw [finrank_real_of_complex, finrank_plane]
  rw [(WithLp.linearEquiv 2 ℝ (Plane × ℝ)).finrank_eq, finrank_prod, h₁, finrank_self]⟩

/-- The image of the fundamental class of a compact surface under a collapse is a fixed class. -/
private theorem exists_map_surfaceFundamentalClass :
    ∃ μ : IntegralHomology (Sphere Plane) 4,
      ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
        [CompactSpace X] (hE : finrank ℂ E = 2) (e : OpenPartialHomeomorph X Plane)
        (_ : IsCoordinate (E := E) e) (x : X) (_ : x ∈ e.source) (_ : e x = 0)
        (f : C(X, Sphere Plane)) (_ : ⇑f = collapse e),
        IntegralHomology.map f 4 (surfaceFundamentalClass X hE) = μ := by
  have : ConnectedSpace (Sphere Plane) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere_of_one_le (n := 4) (by norm_num))
  by_cases ho : Nonempty (HomologicalOrientation (Sphere Plane) (EuclideanSpace ℝ (Fin 4)) 4)
  · obtain ⟨o⟩ := ho
    refine ⟨(complexFundamentalOrientation Plane (r := 1) finrank_plane).localIndex o inverseMap 0 •
      o.fundamentalClass (by simp), ?_⟩
    intro E X _ _ _ _ _ _ _ _ hE e he x hx h₀ f hf
    exact (HomologicalOrientation.mapFundamentalClass_def _ _ f).symm.trans
      (mapFundamentalClass_collapse finrank_plane hE e o f hf he.contMDiffOn
        (fun _ h ↦ he.bijective_mfderiv h) hx h₀)
  · refine ⟨0, ?_⟩
    intro E X _ _ _ _ _ _ _ _ hE e he x hx h₀ f hf
    by_contra hne
    exact ho (nonempty_homologicalOrientation_of_ne_zero (by simp) hne)

/-- **Integrals and periods.** The period of a closed four-form on the fundamental class is its
integral times a constant which does not depend on the surface. -/
theorem exists_period_eq_mul_integral :
    ∃ c : ℝ, ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
        [CompactSpace X] [ConnectedSpace X] (hE : finrank ℂ E = 2)
        (σ : closedForms 𝓘(ℝ, E) X 4),
        deRhamPeriodEquiv E X 4 (deRhamCohomology.mk 𝓘(ℝ, E) 4 σ) (surfaceFundamentalClass X hE) =
          c * integralTopForm (surfaceOrientation E X hE) σ.val.val := by
  obtain ⟨μ, hμ⟩ := exists_map_surfaceFundamentalClass
  obtain ⟨η, θ, K, hK, hKb, hθ, hη, hηθ, hi⟩ := exists_sphereForm finrank_plane
  have hc : η ∈ closedForms (𝓡 4) (Sphere Plane) 4 := by
    exact mem_closedForms_of_finrank_le (𝓡 4) (by simp) η
  refine ⟨deRhamPeriodEquiv (EuclideanSpace ℝ (Fin 4)) (Sphere Plane) 4
    (deRhamCohomology.mk (𝓡 4) 4 ⟨η, hc⟩) μ, ?_⟩
  intro E X _ _ _ _ _ _ _ _ _ hE σ
  obtain ⟨e, he, hx, h₀⟩ := exists_isCoordinate (F := Plane) finrank_plane hE
    (Classical.arbitrary X)
  have her := contMDiffOn_real e.open_source he.contMDiffOn
  have hf := contMDiff_collapse (n := 4) e her he.closedBall_subset
  have hτ := (integral_collapse finrank_plane hE he hK hKb hθ hη hηθ).trans hi
  have h := deRhamPeriodEquiv_pullback (f := collapse e) hf 4
    (deRhamCohomology.mk (𝓡 4) 4 ⟨η, hc⟩) (surfaceFundamentalClass X hE)
  rw [hμ E X hE e he _ hx h₀ ⟨collapse e, hf.continuous⟩ rfl, deRhamCohomology.map_mk] at h
  have hτ' : integralTopForm (surfaceOrientation E X hE)
      (closedForms.mpullback (collapse e) hf 4 ⟨η, hc⟩).val.val = 1 := by
    rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback]
    exact hτ
  rw [topClass_eq_integral_smul _ hτ', map_smul, ← h]
  exact mul_comm _ _

end ComplexGeometry.SphereCollapse
