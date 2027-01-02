module

import ComplexGeometry.Manifold.OneForm.Integral.SmoothLoopPeriods
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperLogForm
public import ComplexGeometry.Surface.Inoue.Family.InoueOverOpen
import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
import ComplexGeometry.Fibration.Connected.FiberTrace
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormRealization
import ComplexGeometry.Manifold.OneForm.Integral.OneFormNaturality
import ComplexGeometry.Manifold.OneForm.Integral.Path
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Manifold.OneForm.Integral.SmoothRepresentative
import ComplexGeometry.Surface.Inoue.Period.TubePeriod

/-!
# Positive integrals on smooth loops in each Inoue fiber

The same loop works for the logarithmic form on the open tube and a
closed form on the entire space. Its base point in the fiber is arbitrary.
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  {e : E ≃ₗ[ℂ] F × ℂ} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π}
  {V : Opens B} (h : HasInoueFibersOn e hp V)
  (hd : IsDiscrete (V : Set B)ᶜ) (hn : (V : Set B).Nonempty)

namespace HasInoueFibersOn

include h hd hn

theorem exists_positive_integrals [PreconnectedSpace M] [SigmaCompactSpace M] :
    ∃ (W : UpperAtlas 𝓘(ℂ,E) (fiberTube hp.continuous V)) (β : RealOneForm E M),
      W.logForm.Closed ∧ β.Closed ∧
      (β.pullback E (Subtype.val : fiberTube hp.continuous V → M) - W.logForm).Exact ∧
      ∀ b : V, letI := (regularFiberAtlas e hp b.val (h.regular _ b.property)).chartedSpace
        ∀ x : ↥(π ⁻¹' {b.val}), ∃ f : ℝ → ↥(π ⁻¹' {b.val}),
          ContMDiff 𝓘(ℝ) 𝓘(ℝ,F) ∞ f ∧ (∀ t ≤ 0, f t = x) ∧ (∀ t ≥ 1, f t = x) ∧
          ∃ r : ℝ, 0 < r ∧
            (∫ t in (0 : ℝ)..1, W.logForm.coeff (fiberToTube hp b ∘ f) t 1) = r ∧
            (∫ t in (0 : ℝ)..1, β.coeff (Subtype.val ∘ f) t 1) = r := by
  let := h.pathConnected hd hn
  let U := fiberTube hp.continuous V
  let : ConnectedSpace M := ⟨Nonempty.map (Subtype.val : U → M) inferInstance⟩
  let := isManifold_real E M
  obtain ⟨W,hW⟩ := h.exists_upperAtlas_positive
  obtain ⟨L,hL,he⟩ := (isAnalyticComplement_fiberTube hp hd).exists_extension_logPeriod W
  obtain ⟨β,hb,hK⟩ := hL.exists_closed_form (E := E)
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Subtype.val : U → M) := contMDiff_subtypeVal
  refine ⟨W,β,W.closed_logForm,hb,
    ((hK.pullback hi).exact_sub_iff W.isPeriod_logForm).mpr he,fun b ↦ ?_⟩
  let A := regularFiberAtlas e hp b.val (h.regular _ b.property)
  let := A.chartedSpace
  let := A.isManifold
  let := isManifold_real F (π ⁻¹' {b.val})
  let := (h.inoue _ b.property).surface.connected
  intro x
  obtain ⟨a,ha⟩ := hW b
  obtain ⟨γ,f,hγ,hf,hf',hx,hy⟩ := exists_smooth_hurewicz F x a
  let j : C(π ⁻¹' {b.val},U) := ⟨fiberToTube hp b,(isEmbedding_fiberToTube hp b).continuous⟩
  let k : C(π ⁻¹' {b.val},M) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine ⟨f,hf,hx,hy,_,ha,?_,?_⟩
  · rw [← hγ,hurewicz_map]
    have hj := (contMDiff_real (contMDiff_fiberToTube hp b A.contMDiff_val)).comp hf
    exact W.isPeriod_logForm.integral_eq (γ.map j.continuous)
      (fun t ↦ congrArg j (hf' t)) (fun _ _ ↦ Eventually.of_forall hj)
  · rw [← he,AddMonoidHom.comp_apply,← FirstHomology.map_comp,← hγ,hurewicz_map]
    have hk := (contMDiff_real A.contMDiff_val).comp hf
    exact hK.integral_eq (γ.map k.continuous)
      (fun t ↦ congrArg k (hf' t)) (fun _ _ ↦ Eventually.of_forall hk)

theorem exists_closed_form_of_inoue [PreconnectedSpace M] [SigmaCompactSpace M] :
    ∃ (W : UpperAtlas 𝓘(ℂ,E) (fiberTube hp.continuous V)) (β : RealOneForm E M),
      W.logForm.Closed ∧ β.Closed ∧
      (β.pullback E (Subtype.val : fiberTube hp.continuous V → M) - W.logForm).Exact ∧
      ∀ b (hb : b ∈ V), letI := (regularFiberAtlas e hp b (h.regular b hb)).chartedSpace
        ¬ (β.pullback F (Subtype.val : ↥(π ⁻¹' {b}) → M)).Exact := by
  obtain ⟨W,β,hW,hb,he,hpos⟩ := h.exists_positive_integrals hd hn
  refine ⟨W,β,hW,hb,he,fun b hb' ↦ ?_⟩
  let A := regularFiberAtlas e hp b (h.regular b hb')
  let := A.chartedSpace
  let := A.isManifold
  let := (h.inoue b hb').surface.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(π ⁻¹' {b}))
  obtain ⟨f,hf,hx,hy,r,hr,_,hβ⟩ := hpos ⟨b,hb'⟩ x
  intro hx'
  rw [RealOneForm.coeff_comp β (contMDiff_real A.contMDiff_val) hf,
    hx'.integral_eq_zero hf ((hx _ le_rfl).trans (hy _ le_rfl).symm)] at hβ
  exact hr.ne hβ

end HasInoueFibersOn

end ComplexGeometry
