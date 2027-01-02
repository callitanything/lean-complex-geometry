module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
public import ComplexGeometry.Surface.Period.Trace.Criterion
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A finite family of vector fields computing the trace
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open Bundle TauCeti.SmoothAlmostComplexStructure
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

abbrev FieldSection (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] :=
  ContMDiffSection 𝓘(ℝ,E) E ∞ (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)

def values (v : ι → FieldSection E M) : ι → M → E := fun i x ↦ v i x

theorem exists_family :
    ∃ (r : ℕ) (v : Fin r → FieldSection E M),
      ∀ x : M, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0 := by
  obtain ⟨r,v,hv⟩ := exists_fin_spanning_contMDiffSection (n:=∞) (I:=J) (F:=E)
    (V:=fun x : M ↦ TangentSpace J x)
  refine ⟨r,v,?_⟩
  intro x l hl
  have h : Submodule.span ℝ (range fun i ↦ values v i x) ≤ LinearMap.ker l :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hl i)
  have he : Submodule.span ℝ (range fun i ↦ values v i x) = ⊤ := hv x
  exact LinearMap.ker_eq_top.mp (top_unique (he ▸ h))

omit [T2Space M] [CompactSpace M] in
theorem eval_metric (v : FieldSection E M) (φ : SmoothForm J M ℝ 2) :
    ContMDiff J 𝓘(ℝ) ∞ (fun x : M ↦ φ.val x ![v x,(ofComplexManifold E M).toEndomorphism x (v x)]) := by
  have hw := (ofComplexManifold E M).toEndomorphism.contMDiff.clm_bundle_apply v.contMDiff
  intro x
  have he := (contMDiffAt_totalSpace_iff.1
    (φ.contMDiffAt_eval₂ (b:=id) (v.contMDiff x) (hw x))).2
  simpa [SmoothBundleForm.eval₂_apply] using! he

omit [T2Space M] [CompactSpace M] in
theorem smooth_trace (v : ι → FieldSection E M)
    {β : RoughForm J M ℝ 2} (hb : IsSmoothForm J ∞ β) :
    ContMDiff J 𝓘(ℝ) ∞ (formTrace (values v) β) := by
  let φ : SmoothForm J M ℝ 2 := ⟨β,hb.mem_smoothBundleForms⟩
  apply ContMDiff.sum
  intro i _
  have ht := eval_metric (v i) φ
  have eqv (x : M) : (ofComplexManifold E M).toEndomorphism x (v i x) =
      (I • values v i x : E) := ofComplexManifold_apply x (values v i x)
  simpa only [eqv] using! ht

end ComplexGeometry.SurfaceAnalysis.Potentials
