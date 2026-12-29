module

public import ComplexGeometry.Surface.Metric.Adjoint.Transfer
public import ComplexGeometry.Surface.Intersection.Positive.Rank
public import ComplexGeometry.Surface.Period.Trace.Charts
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# A perturbed adjoint equation on a complex surface
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
open ComplexGeometry
namespace ComplexGeometry.SurfaceAnalysis.Adjoint

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
set_option Elab.async false

def Perturbed (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] : Prop :=
  ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x))
    (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2))),
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) := ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    PairDefect o

theorem perturbed_transfer (φ : Diffeomorph I J M N ∞) (he : finrank ℝ E = 4)
    (hs : Perturbed E M) : Perturbed F N := by
  intro g o'
  let hι : Fintype.card (Fin (2+2)) = finrank ℝ E := by simp [he]
  have hd : ∀ x, (mfderiv I J φ x).IsInvertible := fun _ ↦ φ.isInvertible_mfderiv (by simp)
  have hf : ContMDiff I J 1 φ := φ.contMDiff.of_le (by simp)
  let o := o'.pullback hf hd hι
  have hf' : ContMDiff I J (∞ + 1) φ := φ.contMDiff.of_le (by simp)
  have hin : ∀ x, Injective (mfderiv I J φ x) := fun x ↦ (hd x).injective
  let r := g.pullback φ hf' hin
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨r.toRiemannianMetric⟩
  let : RiemannianBundle (fun x : N ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle r
  let : IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact pair_defect_transfer φ o o'
    (fun x v w ↦ (g.pullback_inner φ hf' hin x v w).symm)
    (o'.isOrientationPreservingAt_pullback hf hd hι) (hs r o)

local notation "V" => CoordinateSpace 4
local notation "D" => 𝓘(ℝ,V)
theorem perturbed_four {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace 4) X]
    [IsManifold 𝓘(ℝ,CoordinateSpace 4) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hb : firstBettiNumber X = 0) : Perturbed V X := by
  intro g o
  let : RiemannianBundle (fun x : X ↦ TangentSpace D x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle D ∞ V (fun x : X ↦ TangentSpace D x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have he : finrank ℝ V = 3+1 := by simp [CoordinateSpace]
  have hz : finrank ℝ (deRhamCohomology D X 1) = 0 := by
    have hr := o.finrank_deRhamCohomology_eq_finrank_singularHomology he (show 3+1 = 3+1 from rfl)
    rw [← (harmonicFormsEquivDeRhamCohomology o (show 1+3=2+2 from rfl)).finrank_eq,
      (harmonicForms.hodgeStar o (show 1+3=2+2 from rfl) (show 3+1=2+2 from rfl)).finrank_eq,
      (harmonicFormsEquivDeRhamCohomology o (show 3+1=2+2 from rfl)).finrank_eq,
      hr,← (Betti.realHomologyEquiv X 1).finrank_eq]
    have hc : finrank ℝ (TensorProduct ℤ ℝ (IntegralHomology X 1)) = finrank ℤ (IntegralHomology X 1) :=
      congrArg Cardinal.toNat (TensorProduct.isBaseChange ℤ (IntegralHomology X 1) ℝ).rank_eq
    rw [hc,← bettiNumber_toNat, show bettiNumber X 1 = 0 from hb]
    rfl
  exact kernel_forms o hz

open ComplexGeometry.SurfaceAnalysis.Potentials
open scoped TauCeti.ComplexManifold

theorem surface_pair_defect {G X : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [TopologicalSpace X] [ChartedSpace G X] [IsManifold 𝓘(ℂ,G) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : finrank ℂ G = 2) (hb : firstBettiNumber X = 0) : Perturbed G X := by
  let := realCharts X h
  let := realCharts_smooth (M:=X) h
  exact perturbed_transfer (rechart (M:=X) h) (by simp [CoordinateSpace]) (perturbed_four hb)

end ComplexGeometry.SurfaceAnalysis.Adjoint
