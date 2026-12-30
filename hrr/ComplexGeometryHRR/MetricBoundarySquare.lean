module

public import ComplexGeometryHRR.MetricCenterClifford

@[expose] public section

/-! The actual Dolbeault boundary commutes with the metric comparison
and the Clifford operation for the same Hermitian metric. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol ComplexGeometry.FrechetOperator
open scoped Bundle Manifold TensorProduct ComplexOrder ContDiff
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace coreNorm coreNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) {ke ko : ℕ}
  (ee : EuclideanSpace ℂ (Fin ke) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 0)
  (eo : EuclideanSpace ℂ (Fin ko) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 1)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "Ev" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "Od" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)
local notation "p" => (cotangentProjection (n := n * 2) (M := X) : _ → X)
local notation "K" => cotangentZeroSet (n := n * 2) (M := X)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
theorem metric_boundary_square :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    letI := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
    letI := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ke)) Ev
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ko)) Od
    letI := modelTopology (EuclideanSpace ℂ (Fin ke))
      (productCore b P 0 (degree (0 : ZMod 2).val) ee).Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin ko))
      (productCore b P 0 (degree (1 : ZMod 2).val) eo).Fiber
    let Hm := tangentHermitian b g
    letI : ∀ x, NormedAddCommGroup (HT x) := Hm.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (HT x) := Hm.fiberInnerProductSpace
    ∃ U : RelativeTriple (p *ᵖ Ev) (p *ᵖ Od) Kᶜ,
      (CompactSupportTriple.mk K isCompact_cotangentZeroSet U).compactSupportClass =
        dolbeault_class b P g h ee eo ∧
      ∀ (x : X) (u : TangentSpace 𝓘(ℝ, W) x) (hu : u ≠ 0)
        (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) 0) (v : V x),
      U.linearEquiv (flatPunctured b g x u hu)
          ((metricGlobalIso (P := P) b g 0 ee).linearEquiv x (a ⊗ₜ[ℂ] v)) =
        (metricGlobalIso (P := P) b g 1 eo).linearEquiv x
          ((cliffordSymbolParity (show HT x from realToHolomorphic b x u) 0 a) ⊗ₜ[ℂ] v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
  let := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ke)) Ev
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ko)) Od
  let := modelTopology (EuclideanSpace ℂ (Fin ke))
    (productCore b P 0 (degree (0 : ZMod 2).val) ee).Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin ko))
    (productCore b P 0 (degree (1 : ZMod 2).val) eo).Fiber
  let Hm := tangentHermitian b g
  let : ∀ x, NormedAddCommGroup (HT x) := Hm.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (HT x) := Hm.fiberInnerProductSpace
  obtain ⟨U, hclass, hact⟩ := boundary_along_flat b P g h ee eo
  refine ⟨U, hclass, ?_⟩
  intro x u hu a v
  obtain ⟨B, _, hB⟩ := formula_97 (g.property.1 x)
  apply (oddCoordinates b P eo x (g.val x) B hB).injective
  apply (coefficientColumns n r 1).symm.injective
  rw [hact x u hu B hB]
  rw [global_even_normal_read b P g ee x B hB a v,
    global_odd_normal_read b P g eo x B hB (cliffordSymbolParity (show HT x from realToHolomorphic b x u) 0 a) v]
  rw [LinearMap.lTensor_tmul]
  congr 1
  exact (center_normal_clifford (P := P) b g x B hB (realToHolomorphic b x u) a).symm
