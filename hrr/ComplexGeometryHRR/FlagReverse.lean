/-
The comparison of the flag topologies is adapted from
AtiyahSinger/Topology/ComplexThomCharacter.lean, Lean-Atiyah-Singer,
revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Apply the flag splitting to the conjugate bundle.
-/
module

public import ComplexGeometryHRR.SplitReverse
public import AtiyahSinger.Topology.ComplexThomCharacter

@[expose] public section

/-! The conjugate Todd series is the original Todd series with the
formal variable negated. The real tangent comparison uses the full series. -/

noncomputable section
namespace IndexInterop.Bar

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle

attribute [local instance] finiteSumTopology isFiniteRank_finiteSum
  sumTopology isFiniteRank_sum isFiniteRank_pullback

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E)
  (hb : ContinuousHermitianMetric (fun x ↦ Bar (E x)))

omit [CompactSpace X] [T2Space X] in
theorem reverse_iff {a b : ∀ k, singularCohomology ℚ X (2 * k)} :
    series a = PowerSeries.rescale (-1) (series b) ↔
      ∀ k, a k = (-1 : ℚ) ^ k • b k := by
  have e : series (fun k ↦ (-1 : ℚ) ^ k • b k) = PowerSeries.rescale (-1) (series b) := by
    simpa using series_sign b 0
  rw [← e]
  exact ⟨fun H k ↦ congrFun (series_ext H) k, fun H ↦ congrArg series (funext H)⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Pull back both bundles to the flag of the first. There is no choice
of a continuous orthonormal frame or an antiholomorphic involution. -/
theorem inverse_series (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r) :
    series (inverseToddClassComponent (fun x ↦ Bar (E x)) hb) =
      PowerSeries.rescale (-1) (series (inverseToddClassComponent E h)) := by
  apply reverse_iff.mpr
  intro j
  classical
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let V := EuclideanSpace ℂ (Fin r)
  let := nativeModelTopology E V
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  let hN := h.nativeModelMetric r
  let := hermitianFlagTopology r E hN
  let Q := HermitianFlagBundle r E hN
  let p := hermitianFlagProjection r E hN
  let : CompactSpace Q := by
    constructor
    simpa only [Set.preimage_univ] using
      (hermitianFlagProjection_isProperMap r E hN).isCompact_preimage isCompact_univ
  let : T2Space Q := t2Space_hermitianFlagBundle r E hN
  let L := HermitianFlagLine r E hN
  let : ∀ i, TopologicalSpace (TotalSpace Unit (L i)) :=
    fun i ↦ hermitianFlagLineTopology r E hN i
  let : ∀ i, IsFiniteRank (L i) := fun i ↦ isFiniteRank_hermitianFlagLine r E hN i
  let := finiteSumTopology r L
  have hline (i : Fin r) (q : Q) : Module.finrank ℂ (L i q) = 1 := q.2.property.2.1 i
  let P := (p : Q → X) *ᵖ E
  let := isFiniteRank_pullback (E := E) p
  let hP := h.pullback p
  -- The inverse phantom retyping recovers the original Unit pullback topology exactly.
  have ht := ContinuousHermitianMetric.modelTopology_nativeModelTopology (E := E) r
  dsimp only at ht
  let originalTopology : TopologicalSpace (TotalSpace Unit E) := inferInstance
  let := modelTopology V E
  let nativeSplit := hermitianFlagSplitting r E hN
  let splitLinear (q : Q) : P q ≃ₗ[ℂ] FiniteSum r L q :=
    (nativeSplit.linearEquiv q).symm
  have hforward : Continuous (fun z : TotalSpace Unit P ↦
      (⟨z.proj, splitLinear z.proj z.snd⟩ : TotalSpace Unit (FiniteSum r L))) :=
    nativeSplit.continuous_symm
  have hbackward : Continuous (fun z : TotalSpace Unit (FiniteSum r L) ↦
      (⟨z.proj, (splitLinear z.proj).symm z.snd⟩ : TotalSpace Unit P)) :=
    nativeSplit.continuous_total
  let := originalTopology
  have hpullback :
      @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance (modelTopology V E) =
        @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance inferInstance :=
    congrArg (fun t ↦ @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance t) ht
  let e : Iso P (FiniteSum r L) :=
    { linearEquiv := splitLinear
      continuous_total := by
        rw [hpullback] at hforward
        exact hforward
      continuous_symm := by
        rw [hpullback] at hbackward
        exact hbackward }
  apply hermitianFlagProjection_cohomology_injective ℚ r E hN (2 * j)
  rw [map_smul, inverseToddClassComponent_pullback, inverseToddClassComponent_pullback]
  have hs := series_split hP (hb.pullback p) r L hline e
  exact reverse_iff.mp hs j

private theorem unique_inverse {R : Type*} [CommMonoid R] {a b c : R} (ha : a * b = 1)
    (hc : c * b = 1) : a = c := by
  calc
    a = a * (c * b) := by rw [hc, mul_one]
    _ = c * (a * b) := mul_left_comm _ _ _
    _ = c := by rw [ha, mul_one]

theorem todd_series (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r) :
    series (toddClassComponent (fun x ↦ Bar (E x)) hb) =
      PowerSeries.rescale (-1) (series (toddClassComponent E h)) := by
  apply unique_inverse (todd_series_mul_inverse _ hb)
  rw [inverse_series E h hb r hr, ← map_mul, todd_series_mul_inverse, map_one]

theorem todd_iso_sum {G : X → Type u} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    (g : ContinuousHermitianMetric G) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)
    (e : Iso G (E ×ᵇ (fun x ↦ Bar (E x)))) :
    series (toddClassComponent G g) = series (toddClassComponent E h) *
      PowerSeries.rescale (-1) (series (toddClassComponent E h)) := by
  let hb := (nonempty_continuousHermitianMetric (fun x ↦ Bar (E x))).some
  have he : series (toddClassComponent G g) =
      series (toddClassComponent (E ×ᵇ (fun x ↦ Bar (E x))) (h.sum hb)) := by
    apply unique_inverse (todd_series_mul_inverse G g)
    rw [series_iso g (h.sum hb) e, todd_series_mul_inverse]
  rw [he, ← todd_series E h hb r hr, ← series_cup]
  exact congrArg series (funext (toddClassComponent_sum E h _ hb))

end IndexInterop.Bar
