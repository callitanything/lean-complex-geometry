/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Deformation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Topology.Order.Sublevel
import TauCeti.Dynamics.Flow.Conjugacy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Deformation of sublevels

Let `f` be a smooth real function on a boundaryless finite-dimensional manifold `M`, and let
`a ≤ b` be such that the band `f⁻¹[a, b]` is compact and contains no critical point of `f`. Then
the sublevel `M_b = {f ≤ b}` deformation retracts onto `M_a = {f ≤ a}`, by a homotopy fixing
`M_a` pointwise (`TauCeti.exists_sublevelDeformation`); in particular the inclusion of `M_a` into
`M_b` is a homotopy equivalence (`TauCeti.exists_sublevelHomotopyEquiv`). The manifold itself need
not be compact, nor σ-compact.

Since `M_a` is a strong deformation retract of `M_b`, any two retractions of `M_b` onto `M_a` are
homotopic relative to `M_a` (`TauCeti.homotopicRel_sublevel_retraction`). So the retraction is
determined up to such homotopy by `f`, `a` and `b` alone, whatever vector field or metric produced
it. In particular, for `a ≤ a' ≤ b' ≤ b`, the retraction of `M_b` restricted to `M_{b'}` is
homotopic relative to `M_a` to the composite of the retractions of `M_{b'}` onto `M_{a'}` and of
`M_{a'}` onto `M_a` (`TauCeti.homotopicRel_sublevel_retraction_comp_sublevelInclusion`).

Following Milnor, the deformation is the flow of a vector field `X` with `df(X) = -1` on the band,
along which `f` decreases at unit speed. Since `df(X) ≤ 0` everywhere, the time-`(b - a)` map of
this flow is a diffeomorphism of `M` carrying `M_b` onto `M_a` and the level `f⁻¹(b)` onto
`f⁻¹(a)` (`TauCeti.exists_diffeomorph_sublevel`); in particular `M_b` is homeomorphic to `M_a`
(`TauCeti.exists_sublevelHomeomorph`).

Following each point of the band down its flow line to the level `a` shows that the band itself is
a product: `f⁻¹[a, b]` is homeomorphic to `f⁻¹(a) × [a, b]` by a homeomorphism preserving the value
of `f` and fixing the level `f⁻¹(a)` (`TauCeti.exists_bandHomeomorph`).

Running such a flow for a longer time deforms the whole manifold, through maps along which `f`
never increases, so that `M_b` ends in the open sublevel `{f < a}`
(`TauCeti.exists_ambientSublevelDeformation`). Across a critical level `c` the same flow, built
away from a compact neighbourhood of the critical points, deforms `{f ≤ c + ε}` into
`{f < c - ε} ∪ U` for any open `U` containing the critical points of a compact band around `c`
(`TauCeti.exists_criticalLevelDeformation`). These critical points may be degenerate, and need
not be finite in number. Such ambient deformations are the steps of the Lusternik–Schnirelmann
bound on the number of critical points of a smooth function.

## Main declarations

* `TauCeti.exists_flow_apply_eq_sub_of_isCompact`: a smooth flow along which `f` never
  increases, lowering `f` at unit speed near a compact set without critical points.
* `TauCeti.exists_flow_apply_eq_sub`: such a flow lowering `f` at unit speed through a compact band
  without critical points.
* `TauCeti.exists_sublevelDeformation` and `TauCeti.exists_sublevelHomotopyEquiv`: the deformation
  retraction of `M_b` onto `M_a` and the resulting homotopy equivalence.
* `TauCeti.homotopicRel_sublevel_retraction` and
  `TauCeti.homotopicRel_sublevel_retraction_comp_sublevelInclusion`: retractions of `M_b` onto
  `M_a` are unique up to homotopy relative to `M_a`, and so commute with restriction to smaller
  bands.
* `TauCeti.exists_diffeomorph_sublevel` and `TauCeti.exists_sublevelHomeomorph`: a diffeomorphism
  of `M` carrying `M_b` onto `M_a` and `f⁻¹(b)` onto `f⁻¹(a)`, and the resulting homeomorphism
  `M_b ≃ₜ M_a`.
* `TauCeti.exists_bandHomeomorph`: the product structure `f⁻¹[a, b] ≃ₜ f⁻¹(a) × [a, b]` of the
  band.
* `TauCeti.exists_ambientSublevelDeformation`: a deformation of `M` carrying `M_b` into `{f < a}`.
* `TauCeti.exists_criticalLevelDeformation`: a deformation of `M` carrying `{f ≤ c + ε}` into
  `{f < c - ε} ∪ U`, for arbitrary, possibly degenerate, critical points in `U`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965,
  Theorem 3.4.
* O. Cornea, G. Lupton, J. Oprea and D. Tanré, *Lusternik–Schnirelmann Category*, Mathematical
  Surveys and Monographs 103, American Mathematical Society, 2003, Chapter 1.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ}

/-- **A descending flow lowering `f` at unit speed near a compact set of regular points.** If `f`
is smooth and the compact set `K` contains no critical point of `f`, there is a flow `φ` on `M`,
jointly smooth in time and space, along which `f` never increases, and an open neighbourhood `U`
of `K` such that `f` decreases at unit speed along every orbit segment lying in `U`: if
`φ s x ∈ U` for all `s ∈ [r, t]`, then `f (φ t x) = f (φ r x) - (t - r)`. -/
theorem exists_flow_apply_eq_sub_of_isCompact (hf : ContMDiff I 𝓘(ℝ) ∞ f) {K : Set M}
    (hK : IsCompact K) (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ ∃ U, IsOpen U ∧ K ⊆ U ∧
        ∀ x r t, r ≤ t → (∀ s ∈ Icc r t, φ s x ∈ U) → f (φ t x) = f (φ r x) - (t - r) := by
  -- Work on the self-modelled copy `M'` of `M`, which has the same topology.
  set e := BoundarylessModel.homeomorph I M with he
  let M' := BoundarylessModel I M
  set f' : M' → ℝ := f ∘ e.symm with hf'_def
  have : T2Space M' := e.symm.isEmbedding.t2Space
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' := by
    have h := (BoundarylessModel.diffeomorph I (M := M) ∞).symm.contMDiff
    rw [BoundarylessModel.coe_diffeomorph_symm, ← he] at h
    exact hf.comp h
  have hreg' : ∀ y ∈ e '' K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f' y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [hf'_def, he, BoundarylessModel.mfderiv_source_eq_zero_iff] at h0
    exact hreg x hx (by rwa [Homeomorph.symm_apply_apply] at h0)
  obtain ⟨X, hX, hXle, ⟨U, hUo, hKU, hXU⟩, C, hC, hXC⟩ :=
    exists_vectorField_mvfderiv_eq_neg_one hf' (hK.image e.continuous) hreg'
  have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M')) := hX.of_le (by simp)
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hX1 hC hXC
  set ψ := globalFlow X hX1 hcomplete
  have hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f' := hf'.mdifferentiable (by simp)
  -- Conjugate the flow on `M'` back to `M`.
  have hφ : ∀ t x, f (e.symm.conjFlow ψ t x) = f' (ψ t (e x)) := fun t x ↦ by
    rw [Homeomorph.conjFlow_apply, Homeomorph.symm_symm, hf'_def, comp_apply]
  refine ⟨e.symm.conjFlow ψ, ?_, fun x ↦ ?_, e ⁻¹' U, hUo.preimage e.continuous,
    fun x hx ↦ hKU ⟨x, hx, rfl⟩, fun x r t hrt hU ↦ ?_⟩
  · have h := (BoundarylessModel.diffeomorph I (M := M) ∞).symm.contMDiff.comp
      ((contMDiff_globalFlow_uncurry hcomplete le_top hX).comp (contMDiff_fst.prodMk
        ((BoundarylessModel.diffeomorph I (M := M) ∞).contMDiff.comp contMDiff_snd)))
    rw [BoundarylessModel.coe_diffeomorph_symm, BoundarylessModel.coe_diffeomorph, ← he] at h
    convert h using 1
    ext p
    rw [Homeomorph.conjFlow_apply, Homeomorph.symm_symm, comp_apply, comp_apply, comp_apply]
  · simp only [hφ]
    exact (isMIntegralCurve_globalFlow hX1 hcomplete (e x)).antitone_comp (fun _ ↦ hfd _)
      fun _ ↦ hXle _
  -- Along the orbit segment in `U`, `f` has derivative `-1`.
  have hd : ∀ s ∈ Icc r t, HasDerivAt (fun s ↦ f' (ψ s (e x))) (-1) s := by
    intro s hs
    have hsU : ψ s (e x) ∈ U := by
      simpa [Homeomorph.conjFlow_apply] using hU s hs
    have h := Manifold.hasDerivAt_comp_curve (hfd _)
      (isMIntegralCurve_globalFlow hX1 hcomplete (e x) s)
    rwa [hXU _ hsU] at h
  simp only [hφ]
  exact eq_of_has_deriv_right_eq (f' := fun _ ↦ -1)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ ↦ ((hasDerivAt_id s).sub_const r).const_sub _ |>.hasDerivWithinAt)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) (by fun_prop) (by simp)
    t ⟨hrt, le_rfl⟩

/-- **A unit-speed descending flow across a band without critical points.** If `f` is smooth and
the band `f⁻¹[a, b]` is compact and contains no critical point of `f`, there is a flow `φ` on `M`,
jointly smooth in time and space, along which `f` never increases, strictly decreases from every
point of the band, and decreases at unit speed through the band: if `f x ≤ b`, `t ≥ 0` and
`f x - t ≥ a`, then `f (φ t x) = f x - t`. -/
theorem exists_flow_apply_eq_sub (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ (∀ x t, a ≤ f x → f x ≤ b → 0 < t → f (φ t x) < f x) ∧
      ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t := by
  obtain ⟨φ, hφs, hanti, U, hU, hKU, hφU⟩ :=
    exists_flow_apply_eq_sub_of_isCompact hf hcompact fun x hx ↦ hreg x hx.1 hx.2
  -- An orbit passing through `U` at time `u` stays in `U` for a while after `u`.
  have hnear : ∀ x u, φ u x ∈ U → ∃ η > 0, ∀ s ∈ Icc u (u + η), φ s x ∈ U := by
    intro x u hu
    obtain ⟨η, hη, hball⟩ :=
      Metric.isOpen_iff.1 (hU.preimage (φ.continuous continuous_id continuous_const)) u hu
    refine ⟨η / 2, by positivity, fun s hs ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨φ, hφs, hanti, fun x t hxa hxb ht ↦ ?_, fun x t ht hxt hxb ↦ ?_⟩
  · obtain ⟨η, hη, hηU⟩ := hnear x 0 (by rw [φ.map_zero_apply]; exact hKU ⟨hxa, hxb⟩)
    have h := hφU x 0 (min η t) (by positivity) fun s hs ↦
      hηU s ⟨hs.1, by linarith [hs.2, min_le_left η t]⟩
    rw [φ.map_zero_apply] at h
    calc f (φ t x) ≤ f (φ (min η t) x) := hanti x (min_le_right _ _)
      _ < f x := by rw [h]; linarith [lt_min hη ht]
  -- The set of times at which the unit-speed identity holds is closed and contains `0`; after any
  -- such time before `t` the orbit is in the band, hence in `U`, for a while.
  let S := {u : ℝ | f (φ u x) = f x - u}
  have hS : IsClosed S := isClosed_eq (hf.continuous.comp
    (φ.continuous continuous_id continuous_const)) (continuous_const.sub continuous_id)
  suffices Icc 0 t ⊆ S from this ⟨ht, le_rfl⟩
  refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
  · simp [S]
  rintro u ⟨hu, hu0, hut⟩
  have hu' : f (φ u x) = f x - u := hu
  obtain ⟨η, hη, hηU⟩ :=
    hnear x u (hKU ⟨by rw [hu']; linarith, by rw [hu']; linarith⟩)
  filter_upwards [Ioo_mem_nhdsGT (show u < u + η by linarith)] with s hs
  have h := hφU x u s hs.1.le fun r hr ↦ hηU r ⟨hr.1, hr.2.trans hs.2.le⟩
  simp only [S, mem_ofPred_eq]
  linarith

/-- **Deformation of sublevels across a band without critical points** (Milnor, Theorem 3.1). If
`f` is smooth, `a ≤ b`, and the band `f⁻¹[a, b]` is compact and contains no critical point of `f`,
then the sublevel `{f ≤ a}` is a strong deformation retract of `{f ≤ b}`: there is a retraction
`r` of `{f ≤ b}` onto `{f ≤ a}` and a homotopy from the inclusion of `r` to the identity fixing
`{f ≤ a}` pointwise. -/
theorem exists_sublevelDeformation (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ r : C({x | f x ≤ b}, {x | f x ≤ a}),
      (∀ x, r (sublevelInclusion f a b hab x) = x) ∧
      Nonempty (ContinuousMap.HomotopyRel
        ((sublevelInclusion f a b hab).comp r)
        (ContinuousMap.id _) {x | f x ≤ a}) := by
  obtain ⟨φ, -, -, -, hφ⟩ := exists_flow_apply_eq_sub hf hcompact hreg
  obtain ⟨r, -, hr, hH⟩ :=
    exists_sublevelDeformation_of_apply_eq_sub hf.continuous hab φ φ.cont' φ.map_zero_apply hφ
  exact ⟨r, hr, hH⟩

/-- **The sublevels on either side of a band without critical points are homotopy equivalent.**
Under the hypotheses of `TauCeti.exists_sublevelDeformation`, the inclusion of `{f ≤ a}` into
`{f ≤ b}` is a homotopy equivalence. -/
theorem exists_sublevelHomotopyEquiv (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ e : ContinuousMap.HomotopyEquiv {x | f x ≤ a} {x | f x ≤ b},
      ∀ x : {x | f x ≤ a}, (e x : M) = x := by
  obtain ⟨r, hr, ⟨F⟩⟩ := exists_sublevelDeformation hf hab hcompact hreg
  rw [sublevelInclusion_eq_inclusion] at hr F
  exact ⟨.ofDeformationRetraction (.inclusion _) r hr (ContinuousMap.HomotopicRel.homotopic ⟨F⟩),
    fun _ ↦ by simp⟩

/-- **Retractions across a band without critical points are unique up to homotopy.** Under the
hypotheses of `TauCeti.exists_sublevelDeformation`, any two retractions of `{f ≤ b}` onto
`{f ≤ a}` are homotopic relative to `{f ≤ a}`. In particular, the deformation retraction does not
depend, up to such a homotopy, on the descending vector field or the metric used to build it. -/
theorem homotopicRel_sublevel_retraction (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0)
    {r r' : C({x | f x ≤ b}, {x | f x ≤ a})}
    (hr : ∀ x, r (sublevelInclusion f a b hab x) = x)
    (hr' : ∀ x, r' (sublevelInclusion f a b hab x) = x) :
    r.HomotopicRel r' {x | f x ≤ a} := by
  obtain ⟨r₀, -, h₀⟩ := exists_sublevelDeformation hf hab hcompact hreg
  exact (ContinuousMap.HomotopicRel.of_leftInverse h₀ hr).symm.trans
    (ContinuousMap.HomotopicRel.of_leftInverse h₀ hr')

end Flow

end TauCeti
