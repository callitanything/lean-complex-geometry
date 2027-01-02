module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
public import ComplexGeometry.Manifold.Hermitian.Metric
public import ANNS.ChapterIII.KahlerCondition
public import ANNS.ChapterIII.RealizeBidegree
public import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential

/-!
# The coordinate matrix of a Hermitian metric

In linear coordinates on the model space, the fundamental form `ω` of a Hermitian metric is
`i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ` for a positive definite matrix `a`. This gives the metric of the vendored
theory of forms in coordinate displays.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle.Presentation FormComparison
open ANNS.ChapterIII.OneOne
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold ComplexConjugate Matrix

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : HermitianMetric E M)

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The fundamental form with complex values. -/
@[expose] def complexFundamentalForm : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (1 + 1) :=
  TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g.fundamentalForm

theorem complexFundamentalForm_apply (x : M) (v w : E) :
    g.complexFundamentalForm.val x ![v, w] = (g.inner x (Complex.I • v : E) w : ℂ) := by
  rw [complexFundamentalForm, TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  exact congrArg Complex.ofReal (g.fundamentalForm_apply x v w)

omit [FiniteDimensional ℂ E] in
/-- A real two-form that is invariant under multiplication by `i` has type `(1, 1)`. -/
theorem isOfType_one_one_of_invariant (θ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 2)
    (hI : ∀ (x : M) (v w : E),
      θ.val x ![(Complex.I • v : E), (Complex.I • w : E)] = θ.val x ![v, w]) :
    (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).IsOfType
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  refine TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ ?_⟩
  refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two]
  let F : E [⋀^Fin 2]→L[ℝ] ℂ := (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).val x
  have hF (a b : E) : F ![a, b] = (θ.val x ![a, b] : ℂ) := by
    change (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).val x ![a, b] = _
    rw [TauCeti.SmoothForm.coe_mapCoeff]
    exact TauCeti.RoughForm.mapCoeff_apply _ _ x _
  let a : E := v 0
  let b : E := v 1
  have h₀ : Function.update v 0 (J.toEndomorphism x (v 0)) = ![(Complex.I • a : E), b] := by
    funext i
    fin_cases i
    · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x a
    · rfl
  have h₁ : Function.update v 1 (J.toEndomorphism x (v 1)) = ![a, (Complex.I • b : E)] := by
    funext i
    fin_cases i
    · rfl
    · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x b
  have hs : F ![(Complex.I • a : E), b] + F ![a, (Complex.I • b : E)] = 0 := by
    have h := hI x a (Complex.I • b : E)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
    have hn : θ.val x ![(Complex.I • a : E), (-b : E)] = -θ.val x ![(Complex.I • a : E), b] := by
      have hu (c : E) : Function.update ![(Complex.I • a : E), b] 1 c =
          ![(Complex.I • a : E), c] := by
        funext i
        fin_cases i <;> rfl
      have h₂ := (θ.val x).map_update_smul ![(Complex.I • a : E), b] 1 (-1 : ℝ) b
      rw [hu, hu, neg_one_smul, neg_one_smul] at h₂
      exact h₂
    rw [hF, hF, ← h, hn]
    push_cast
    ring
  refine (congrArg₂ (fun u w ↦ F u + F w) h₀ h₁).trans (hs.trans ?_)
  rw [sub_self, zero_mul, zero_smul]
  rfl

/-- The fundamental form has type `(1, 1)`. -/
theorem isOfType_complexFundamentalForm : g.complexFundamentalForm.IsOfType J₀ 1 1 :=
  isOfType_one_one_of_invariant g.fundamentalForm fun x v w ↦ by
    rw [g.fundamentalForm_apply, g.fundamentalForm_apply, g.inner_I]


end ComplexGeometry.HermitianMetric
