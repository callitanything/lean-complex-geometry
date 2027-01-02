module

import ComplexGeometry.Analysis.HalfPlane.HalfPlaneTranslation
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Surface.Inoue.Upper.Transition
import ComplexGeometry.Surface.Kodaira.Shear.ShearLevel

/-!
# A lifted unit translation has zero log-height increment
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.IsUpperFamilyCover

open InouePlane

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X]
  {C : ModelWithCorners ℂ E I} {π : X → B} {p : InouePlane × B → X}
  (hp : IsUpperFamilyCover C π p) [IsManifold 𝓘(ℂ, ℂ) ∞ B] [SimplyConnectedSpace B]
  [LocallyPathConnectedSpace B]

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

include hp

/-- A lift of a periodic map has a horizontal translation, with no dilation. -/
theorem translation_monodromy {F : ℂ → InouePlane × B}
    (hF : ∀ z : ℂ, 0 < z.im → ContMDiffAt 𝓘(ℂ, ℂ) J ∞ F z)
    (ht : ∀ z : ℂ, 0 < z.im → p (F (z + 1)) = p (F z)) :
    ∃ b : ℝ, ∀ z : ℂ, 0 < z.im → (F (z + 1)).1.val.1 = (F z).1.val.1 + b := by
  let U : Set ℂ := {z | 0 < z.im}
  have hi : Complex.I ∈ U := show 0 < Complex.I.im by simp
  have hU : IsPreconnected U := by
    apply Convex.isPreconnected
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  obtain ⟨A, hx, hA, c, b, hc, ha⟩ := hp.exists_transition hp (ht Complex.I hi).symm
  have h₁ : ContinuousOn F U := fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun z ↦ F (z + 1)) U := by
    apply h₁.comp (continuous_id.add continuous_const).continuousOn
    intro z hz
    change 0 < (z + 1).im
    simpa using (show 0 < z.im from hz)
  have h : U.EqOn (A ∘ F) (fun z ↦ F (z + 1)) := by
    apply hp.covering.eqOn_of_comp_eqOn hU (A.continuous.comp_continuousOn h₁) h₂ _ hi hx
    exact fun z hz ↦ (congrFun hA (F z)).trans (ht z hz).symm
  let f : ℂ → ℂ := fun z ↦ (F z).1.val.1
  have hf (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ f z := by
    have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f z :=
      contDiff_fst.contMDiff.contMDiffAt.comp z
        (contMDiff_subtypeVal.contMDiffAt.comp z (hF z hz).fst)
    exact (hh.mdifferentiableAt (by simp)).differentiableAt
  have he (z : ℂ) (hz : 0 < z.im) : f (z + 1) = c * f z + b := by
    have hh : A (F z) = F (z + 1) := h hz
    exact (congrArg (fun x : InouePlane × B ↦ x.1.val.1) hh.symm).trans (ha (F z)).2
  have hc' := multiplier_eq_one_of_translation hf (fun z _ ↦ (F z).1.property) hc he
  refine ⟨b, fun z hz ↦ ?_⟩
  simpa only [hc', Complex.ofReal_one, one_mul, f] using he z hz

theorem log_height_periodic {F : ℂ → InouePlane × B}
    (hF : ∀ z : ℂ, 0 < z.im → ContMDiffAt 𝓘(ℂ, ℂ) J ∞ F z)
    (ht : ∀ z : ℂ, 0 < z.im → p (F (z + 1)) = p (F z))
    (z : ℂ) (hz : 0 < z.im) :
    Real.log (height (F (z + 1)).1) = Real.log (height (F z).1) := by
  obtain ⟨b, hb⟩ := hp.translation_monodromy hF ht
  simp [height, hb z hz]

end ComplexGeometry.IsUpperFamilyCover
