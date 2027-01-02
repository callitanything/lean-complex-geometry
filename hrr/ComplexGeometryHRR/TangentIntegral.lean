module

public import ComplexGeometryHRR.RealIntegral
public import ComplexGeometryHRR.TangentCycle
public import ComplexGeometryHRR.InterleavedBasis
public import ComplexGeometryHRR.TangentTotal
public import ComplexGeometryHRR.HolomorphicOrientation
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

/-!
The real-tangent pushforward and the canonical complex pushforward agree
for the positive simplex in the interleaved atlas.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle ContDiff Manifold

attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency.types true in
set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward true in
theorem tangent_complex_integral :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    ∀ (G : SmoothTangentMetric (n := n * 2) (M := X)) (h : ContinuousHermitianMetric HT)
      (p : ℕ) (a : compactSupportCohomology ℚ (TotalSpace Unit HT) (p + 2 * n)),
      tangentCohomologyFiberIntegral G (interleavedOrientation b) p
        (compactSupportCohomologyHomeomorphPullback ℚ (realHolomorphicTotal b) (p + n * 2)
          (supportedDegree (congrArg (p + ·) (Nat.mul_comm n 2).symm) a)) =
        h.complexCohomologyFiberIntegral n (holTangent_rank b) p a := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  intro G h p a
  let : RiemannianBundle RT := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle W RT :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let hr := holTangent_rank b
  let O := interleavedOrientation b
  let o := tangentCohomologyOrientation G O
  let : ∀ x, NormedAddCommGroup (HT x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (HT x) := h.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (HT x) := h.realFiberInnerProductSpace
  let := nativeModelTopology HT (EuclideanSpace ℝ (Fin (2 * n)))
  let := h.realNativeFiberBundle n hr
  let := h.realNativeVectorBundle n hr
  let := h.realNativeRiemannianBundle n hr
  let k : ∀ x, H n ≃ₗ[ℂ] HT x := fun x ↦ (tangentSpaceCastModel 𝓘(ℂ, H n) x).symm.toLinearEquiv
  let : ∀ x, TopologicalSpace (RT x) := fun x ↦
    (inferInstance : NormedAddCommGroup (RT x)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : ∀ x, TopologicalSpace (HT x) := fun x ↦
    (h.fiberNormedAddCommGroup x).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let D : ∀ x, RT x ≃ₗ[ℝ] HT x :=
    fun x ↦ (realToHolomorphic b x).trans ((k x).restrictScalars ℝ)
  let e (x : X) : RT x ≃L[ℝ] HT x := by
    let : FiniteDimensional ℝ (RT x) :=
      (VectorBundle.continuousLinearEquivAt ℝ W RT x).symm.toLinearEquiv.finiteDimensional
    let := (D x).finiteDimensional
    exact (D x).toContinuousLinearEquiv
  rw [tangent_integral_eq]
  refine real_complex_integral RT o h n hr (Nat.mul_comm n 2) (realHolomorphicTotal b)
    e (fun x v ↦ ?_) ?_ p a
  · rw [realHolomorphicTotal_apply]
    congr 1
  intro x
  let d := ((EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis).map (VectorBundle.continuousLinearEquivAt ℝ W RT x).symm.toLinearEquiv
  let c := (Pi.basisFun ℂ (Fin n)).map (k x)
  have hd : (d.map (e x).toLinearEquiv).reindex (finCongr (Nat.mul_comm n 2)) =
      complexBasisRealification c := by
    ext j
    have hj := congrArg (fun w : Module.Basis (Fin (2 * n)) ℝ (H n) ↦ k x (w j))
      (tangent_paired_basis b x)
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, complexBasisRealification,
      Module.Basis.smulTower'_apply, map_smul] at hj
    simp only [c, Module.Basis.reindex_apply, Module.Basis.map_apply, complexBasisRealification,
      Module.Basis.smulTower'_apply]
    exact hj
  change relativeSingularCohomologyPullback ℚ _ _ (2 * n)
    (relativeSingularCohomologyRationalization _ _ ((h.complexCohomologyOrientation n hr).fiberClass x)) =
    localDegree _ (relativeSingularCohomologyRationalization _ _ (o.fiberClass x))
  have hc : o.fiberClass x = realOrientationClass d d.orientation :=
    positive_tangent_class G O x (interleaved_orientation_chart b x x (DolbeaultRealAtlas.mem b x))
  rw [complex_fiber_positive h n hr x c, hc]
  exact positive_fiber_transport (Nat.mul_comm n 2) (e x) d (complexBasisRealification c) hd

end IndexInterop
