module

public import ComplexGeometry.Manifold.OneForm.Cohomology.SmoothFormComparison
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral

/-!
# Integrating a one-form over the singular edge of a smooth curve

The coordinate on the one-dimensional simplex is the weight of the second
vertex. It agrees with the parameter of the curve, so the integral over the
edge is the interval integral with a positive sign.
-/

@[expose] public noncomputable section

open Function Set MeasureTheory unitInterval IsManifold CategoryTheory Simplicial Convexity
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.Singular

open TauCeti

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : ℝ → M}

/-- The restriction of a curve to the unit interval. -/
def curveEdge (hf : Continuous f) : C(I, M) := ⟨fun t ↦ f t,hf.comp continuous_subtypeVal⟩

theorem edgeEquiv_symm_curve (hf : Continuous f) (x : fullSimplex 1) :
    (TopCat.of M).toSSetObjEquiv _ ((edgeEquiv M).symm (curveEdge hf))
      (fullSimplexEquivStdSimplex 1 x) = f (x.val 0) := by
  have h : (TopCat.of M).toSSetObjEquiv _ ((edgeEquiv M).symm (curveEdge hf))
      (fullSimplexEquivStdSimplex 1 x) =
        curveEdge hf (StdSimplex.homeomorphI (fullSimplexEquivStdSimplex 1 x)) := by
    simp [edgeEquiv]
  rw [h]
  change f (StdSimplex.homeomorphI (fullSimplexEquivStdSimplex 1 x) : ℝ) = _
  congr 1
  exact (StdSimplex.homeomorphI_apply_coe _).trans (fullSimplexEquivStdSimplex_weights_succ x 0)

/-- The smooth singular simplex of a smooth curve. -/
def curveSimplex (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) : SmoothSimplex 𝓘(ℝ,E) M 1 :=
  ⟨(edgeEquiv M).symm (curveEdge hf.continuous),
    mem_smoothSingularSubcomplex_of_contMDiffOn (k := .op ⦋1⦌) _
      (g := fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) (U := univ)
      (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff).contMDiffOn
      Filter.univ_mem (fun x ↦ edgeEquiv_symm_curve hf.continuous x)⟩

theorem curveSimplex_toContinuousMap (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) (x : fullSimplex 1) :
    (curveSimplex hf).toContinuousMap x = f (x.val 0) := by
  rw [SmoothSimplex.toContinuousMap_apply]
  exact edgeEquiv_symm_curve hf.continuous x

theorem integral_curveSimplex (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) (α : RealOneForm E M) :
    (curveSimplex hf).integral α.toRoughForm = ∫ t in (0 : ℝ)..1, α.coeff f t 1 := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hv : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hs : fullSimplex 1 = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Icc 0 1 := by
    ext x
    simp
  rw [(curveSimplex hf).integral_eq_setIntegral_mpullbackWithin α.toRoughForm
    (g := fun x ↦ f (x 0)) (fun x ↦ (curveSimplex_toContinuousMap hf x).symm)]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have he : ∀ x ∈ fullSimplex 1,
      mpullbackWithin 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,E) (fun x ↦ f (x 0)) (fullSimplex 1)
        α.toRoughForm x (fun i ↦ EuclideanSpace.single i 1) = α.coeff f (x 0) 1 := by
    intro x hx
    have hd : MDifferentiableAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,E) (f ∘ P) x :=
      (hf (P x)).mdifferentiableAt (by simp) |>.comp x P.differentiableAt.mdifferentiableAt
    have hm : mfderivWithin 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,E) (f ∘ P) (fullSimplex 1) x =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ,E) f (P x)).comp P := by
      rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_fullSimplex 1 x hx).uniqueMDiffWithinAt) hd,
        mfderiv_comp x ((hf (P x)).mdifferentiableAt (by simp)) P.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv,P.fderiv]
      rfl
    have h1 : P (EuclideanSpace.single 0 1) = 1 := by simp [P]
    refine (mpullbackWithin_apply (f ∘ P) (fullSimplex 1)
      α.toRoughForm x (fun i ↦ EuclideanSpace.single i 1)).trans ?_
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] E ↦
      (show E →L[ℝ] ℝ from α (f (P x))) (L (EuclideanSpace.single 0 1))) hm).trans ?_
    exact congrArg (fun a : ℝ ↦ (show E →L[ℝ] ℝ from α (f (P x)))
      ((show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ) 𝓘(ℝ,E) f (P x)) a)) h1
  rw [setIntegral_congr_fun (isClosed_fullSimplex 1).measurableSet he,hs]
  exact hv.setIntegral_preimage_emb
    ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding
    (fun t ↦ α.coeff f t 1) (Icc 0 1)

end ComplexGeometry.Singular
