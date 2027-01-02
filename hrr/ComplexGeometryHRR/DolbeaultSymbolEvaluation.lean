module

public import ComplexGeometryHRR.DolbeaultDifferential
public import ComplexGeometryHRR.ScalarSymbol
public import AtiyahSinger.Analysis.GlobalDifferentialOperator
public import AtiyahSinger.Geometry.SmoothSectionEvaluation
public import ComplexGeometry.Analysis.Dolbeault.ChartSmooth

@[expose] public section

open Filter
open scoped Topology

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold

noncomputable section

namespace IndexInterop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)
  {ke ko : ℕ}
  (ee : Model ke ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
  (eo : Model ko ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))

local notation "E" => VectorBundleCore.Fiber (productCore b P p (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "F" => VectorBundleCore.Fiber (productCore b P p (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)

omit [T2Space X] [CompactSpace X] in
theorem covector_display (a : P.Display) {x : X} (hx : x ∈ a.base)
    (φ : X → ℝ)
    (hφ : letI := DolbeaultRealAtlas.charted b
      ContMDiff 𝓘(ℝ, RealSpace (n*2)) 𝓘(ℝ, ℝ) ∞ φ)
    (hne : letI := DolbeaultRealAtlas.charted b
      mfderiv 𝓘(ℝ, RealSpace (n*2)) 𝓘(ℝ, ℝ) φ x ≠ 0) :
    DifferentiableAt ℝ (φ ∘ a.e.symm) (a.e x) ∧ fderiv ℝ (φ ∘ a.e.symm) (a.e x) ≠ 0 := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  have he := a.source hx
  have hc : ContMDiffAt 𝓘(ℝ, RealSpace (n*2)) 𝓘(ℝ, H a.dim) ∞ a.e x := by
    apply (DolbeaultRealAtlas.contMDiffAt_iff_chart b a.admitted he).mpr
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [a.e.open_target.mem_nhds (a.e.map_source he)] with z hz
    exact a.e.right_inv hz
  have hd := ((DolbeaultRealAtlas.contMDiffAt_iff_chart b a.admitted he).mp
    hφ.contMDiffAt).differentiableAt (by simp)
  refine ⟨hd, fun hz ↦ hne ?_⟩
  have heq : φ =ᶠ[𝓝 x] (φ ∘ a.e.symm) ∘ a.e := by
    filter_upwards [a.e.open_source.mem_nhds he] with y hy
    simp only [Function.comp_apply, a.e.left_inv hy]
  rw [heq.mfderiv_eq, mfderiv_comp x hd.mdifferentiableAt
    (hc.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hz]
  simp

/-- A single real scalar tests every vector of the actual source fiber. -/
theorem dolbeault_symbol_scalar_evaluation (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
    letI := IndexInterop.SectionModel.externalBundle b P p _ ee
    letI := IndexInterop.SectionModel.externalBundle b P p _ eo
    ∀ ξ : TangentSpace 𝓘(ℝ, RealSpace (n*2)) x →L[ℝ] ℝ, ξ ≠ 0 →
      ∃ φ : X → ℝ, ContMDiff 𝓘(ℝ, RealSpace (n*2)) 𝓘(ℝ, ℝ) ∞ φ ∧ φ x = 0 ∧
        mfderiv 𝓘(ℝ, RealSpace (n*2)) 𝓘(ℝ, ℝ) φ x = ξ ∧
        (∀ a : P.Display, x ∈ a.base → fderiv ℝ (φ ∘ a.e.symm) (a.e x) ≠ 0) ∧
        ∀ v : E x, ∃ s t : smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee,
          s.val x = v ∧ (∀ y, t.val y = (φ y : ℂ) • s.val y) ∧
          (differential b P g h p ee eo).principalSymbol x ξ v =
            Complex.I • (sectionOperator b P g h p ee eo t).val x := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
  let := IndexInterop.SectionModel.externalBundle b P p _ ee
  let := IndexInterop.SectionModel.externalBundle b P p _ eo
  intro ξ hξ
  obtain ⟨φ, hφ, hz, hd, hs⟩ := principal_symbol_scalar_evaluation (differential b P g h p ee eo) x ξ
  refine ⟨φ, hφ, hz, hd, fun a ha ↦ ?_, fun v ↦ ?_⟩
  · exact (covector_display b P a ha φ hφ (by rw [hd]; exact hξ)).2
  · obtain ⟨s, t, he, ht, hdv⟩ := hs v
    let a := LinearEquiv.ofEq _ _ (IndexInterop.SectionModel.sameSections b P p _ ee).symm
    exact ⟨a s, a t, he, ht, hdv⟩


end IndexInterop
