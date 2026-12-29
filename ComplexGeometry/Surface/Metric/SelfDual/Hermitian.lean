module

public import ComplexGeometry.Surface.Metric.SelfDual.Projection
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pullback.Average
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Potential
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic

/-!
# A Hermitian metric on the underlying real tangent bundle
-/

@[expose] public noncomputable section

open ComplexGeometry TauCeti Module Complex ComplexGeometry.SurfaceAnalysis.Pointwise Bundle
open scoped RealInnerProductSpace Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Hodge
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000

open Bundle.ContMDiffRiemannianMetric

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M
set_option backward.isDefEq.respectTransparency.types false

theorem hermitian [T2Space M] [CompactSpace M] :
    ∃ g : ContMDiffRiemannianMetric R ∞ E (fun x : M ↦ TangentSpace R x),
      ∀ (x : M) (v w : TangentSpace R x), g.inner x (J x v) (J x w) = g.inner x v w := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB:= R) (n:=⊤) (F:=E)
    (E:= fun x : M ↦ TangentSpace R x)
  have hc : ContMDiff R ((R).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ (⟨x, ((J).tangentEquiv x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M ↦ TangentSpace R y →L[ℝ] TangentSpace R y))) := by
    simp_rw [SmoothAlmostComplexStructure.tangentEquiv_toContinuousLinearMap]
    exact (J).toEndomorphism.contMDiff
  have hsq (x : M) (v : TangentSpace R x) : (J).tangentEquiv x ((J).tangentEquiv x v) = -v := by
    simp only [SmoothAlmostComplexStructure.tangentEquiv_apply]
    exact (DFunLike.congr_fun ((J).square_neg x) v)
  refine ⟨g.pullbackAverage (J).tangentEquiv hc, ?_⟩
  intro x v w
  simpa only [SmoothAlmostComplexStructure.tangentEquiv_apply] using
    pullbackAverage_inner_apply_apply (J).tangentEquiv hc hsq g x v w

end ComplexGeometry.SurfaceAnalysis.Hodge
