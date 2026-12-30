module

public import ComplexGeometryHRR.MetricPulledBoundary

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
  t2Space_totalSpace locallyCompactSpace_totalSpace sumTopology isFiniteRank_restrict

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

local notation "Z" => TotalSpace Unit HT

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- The actual symbol class, pulled to the holomorphic tangent space by the
same real metric, is the supported Thom image of the coefficient bundle. -/
theorem dolbeault_class_metric_thom :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    letI := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
    letI := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ke)) Ev
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ko)) Od
    compactSupportKZeroHomeomorph (metricCotangentHomeomorph b g).symm
      (dolbeault_class b P g h ee eo) =
    (tangentHermitian b g).supportedThomHom
      ((compactSupportKZeroCompactEquiv X).symm (AtiyahSinger.ComplexBundle.kZeroClass V)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := modelTopology (H r) V
  let := coefficient_finite P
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
  obtain ⟨U, hclass, hact⟩ := metric_boundary_square b P g h ee eo
  let qh := metricCotangentHomeomorph b g
  let q : C(Z, _) := ⟨qh, qh.continuous⟩
  let a := (CompactSupportTriple.mk K isCompact_cotangentZeroSet U).pullback q qh.isProperMap
  have hc : a.control = {z : Z | z.snd = 0} := metricCotangentHomeomorph_control b g
  let e := metricCotangentTwistedIso (P := P) b g 0 ee
  let f := metricCotangentTwistedIso (P := P) b g 1 eo
  have hs : ∀ (z : (a.controlᶜ : Set Z))
      (u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT z.val.proj)) 0)
      (v : V z.val.proj),
      f.linearEquiv z (a.boundary.linearEquiv z (e.symm.linearEquiv z (u ⊗ₜ[ℂ] v))) =
        cliffordSymbolParity z.val.snd 0 u ⊗ₜ[ℂ] v := by
    rintro ⟨⟨x, w⟩, hz⟩ u v
    let t := (realToHolomorphic b x).symm w
    have hw : realToHolomorphic b x t = w := (realToHolomorphic b x).apply_symm_apply w
    have ht : t ≠ 0 := by
      intro h0
      apply hz
      rw [hc]
      change w = 0
      exact hw.symm.trans (by rw [h0, map_zero])
    have he := metricCotangentTwistedIso_apply (P := P) b g 0 ee x w (u ⊗ₜ[ℂ] v)
    have hf := metricCotangentTwistedIso_apply (P := P) b g 1 eo x w
      ((cliffordSymbolParity w 0 u) ⊗ₜ[ℂ] v)
    have einv : e.symm.linearEquiv ⟨x, w⟩ (u ⊗ₜ[ℂ] v) =
        (metricGlobalIso (P := P) b g 0 ee).linearEquiv x (u ⊗ₜ[ℂ] v) := by
      apply (e.linearEquiv ⟨x, w⟩).injective
      change (e.linearEquiv ⟨x, w⟩) ((e.linearEquiv ⟨x, w⟩).symm (u ⊗ₜ[ℂ] v)) = _
      exact (LinearEquiv.apply_symm_apply _ _).trans he.symm
    have hread : a.boundary.linearEquiv ⟨⟨x, w⟩, hz⟩
        ((metricGlobalIso (P := P) b g 0 ee).linearEquiv x (u ⊗ₜ[ℂ] v)) =
        U.linearEquiv (flatPunctured b g x t ht)
          ((metricGlobalIso (P := P) b g 0 ee).linearEquiv x (u ⊗ₜ[ℂ] v)) := by
      exact metric_pulled_boundary_apply b P g ee eo U x w hz t ht rfl _
    calc
      _ = f.linearEquiv ⟨x, w⟩ (a.boundary.linearEquiv ⟨⟨x, w⟩, hz⟩
          ((metricGlobalIso (P := P) b g 0 ee).linearEquiv x (u ⊗ₜ[ℂ] v))) :=
        congrArg (fun y ↦ f.linearEquiv ⟨x, w⟩ (a.boundary.linearEquiv ⟨⟨x, w⟩, hz⟩ y)) einv
      _ = f.linearEquiv ⟨x, w⟩ (U.linearEquiv (flatPunctured b g x t ht)
          ((metricGlobalIso (P := P) b g 0 ee).linearEquiv x (u ⊗ₜ[ℂ] v))) := congrArg _ hread
      _ = f.linearEquiv ⟨x, w⟩ ((metricGlobalIso (P := P) b g 1 eo).linearEquiv x
          ((cliffordSymbolParity (show HT x from realToHolomorphic b x t) 0 u) ⊗ₜ[ℂ] v)) :=
        congrArg _ (hact x t ht u v)
      _ = cliffordSymbolParity w 0 u ⊗ₜ[ℂ] v := by
        have hc' := congrArg (fun y : HT x ↦ cliffordSymbolParity y 0 u ⊗ₜ[ℂ] v) hw
        exact (congrArg (fun y ↦ f.linearEquiv ⟨x, w⟩
          ((metricGlobalIso (P := P) b g 1 eo).linearEquiv x y)) hc').trans hf
  have hcomp := class_of_twisted_square HT Hm.continuous_pairing V a hc e f hs
  have hm := ContinuousHermitianMetric.supportedThomHom_eq
    (ContinuousHermitianMetric.ofInnerProduct HT Hm.continuous_pairing) Hm
  rw [hm] at hcomp
  have hp := (CompactSupportTriple.mk K isCompact_cotangentZeroSet U).compactSupportClass_pullback q qh.isProperMap
  have hh : a.compactSupportClass =
      compactSupportKZeroHomeomorph qh.symm (dolbeault_class b P g h ee eo) := by
    change ((CompactSupportTriple.mk K isCompact_cotangentZeroSet U).pullback q qh.isProperMap).compactSupportClass = _
    rw [hp, hclass]
    rfl
  exact hh.symm.trans hcomp

end IndexInterop
