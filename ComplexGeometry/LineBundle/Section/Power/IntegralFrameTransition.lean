module
public import ComplexGeometry.LineBundle.Section.Power.FrameTransition
public import ComplexGeometry.LineBundle.Exponential.IntegralTransitions
public import ComplexGeometry.Manifold.Extension.LocallyConstantPower
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Locally constant transitions of compatible frames
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  (L : LineCocycle E X ι) (K : LineCocycle E X X) {m : ℕ} (hm : 0 < m)
  (e : (L.power m).Iso K) (U V : X → Opens X) (hdom : K.domain = U)
  (hVU : ∀ i, V i ≤ U i) (t : ∀ i, L.sectionsOn (V i))
  (ht : ∀ i (y : V i), (t i).val y ≠ 0 ∧
      e.hom.val y.val * (t i).val y ^ m =
        (K.localFrame (show U i ≤ K.domain i by rw [hdom])).val (Opens.inclusion (hVU i) y))
  (z : A (GX (TopCat.of X) ℤ) U 1) (lam : ℂ)
  (hmodel : ∀ i j (y : (meet (X := TopCat.of X) U ![i,j] : Opens X)),
    K.factor i j y.val = lam ^ ((m : ℤ) * integralCechTransition z i j y))

/-- Restrict the same ordered integral transition to the refined overlap. -/
@[expose] def refinedIntegralTransition (i j : X) : LocallyConstant (V i ⊓ V j : Opens X) ℤ := by
  let W : Opens X := V i ⊓ V j
  let A : Opens X := meet (X := TopCat.of X) U ![i,j]
  have hWA : W ≤ A := by
    intro x hx k
    fin_cases k
    · exact hVU i hx.1
    · exact hVU j hx.2
  let jmap : W → A := Opens.inclusion hWA
  have hj : Continuous jmap := continuous_subtypeVal.subtype_mk _
  exact ⟨integralCechTransition z i j ∘ jmap,
    (integralCechTransition z i j).isLocallyConstant.comp_continuous hj⟩

include e hdom ht hmodel in
/-- The actual coefficient transition has the prescribed integral power. -/
theorem frameTransition_pow_integral (i j : X) (y : (V i ⊓ V j : Opens X)) :
    frameTransition L t i j y ^ m = lam ^ ((m : ℤ) * refinedIntegralTransition U V hVU z i j y) := by
  rw [frameTransition_pow L t K e U hdom hVU ht i j y]
  have hWA : V i ⊓ V j ≤ meet (X := TopCat.of X) U ![i,j] := by
    intro x hx k
    fin_cases k
    · exact hVU i hx.1
    · exact hVU j hx.2
  simpa [refinedIntegralTransition] using hmodel i j (Opens.inclusion hWA y)

include hm e hdom ht hmodel in
/-- Compatible frame transitions with integral power models are locally constant. -/
theorem frameTransition_locallyConstant (i j : X) :
    IsLocallyConstant (frameTransition L t i j) := by
  have hpow : IsLocallyConstant (fun y : (V i ⊓ V j : Opens X) ↦ frameTransition L t i j y ^ m) := by
    have he : (fun y : (V i ⊓ V j : Opens X) ↦ frameTransition L t i j y ^ m) =
        (fun y ↦ lam ^ ((m : ℤ) * refinedIntegralTransition U V hVU z i j y)) := by
      funext y
      exact frameTransition_pow_integral L K e U V hdom hVU t ht z lam hmodel i j y
    rw [he]
    exact (refinedIntegralTransition U V hVU z i j).isLocallyConstant.comp
      (fun a : ℤ ↦ lam ^ ((m : ℤ) * a))
  apply isLocallyConstant_of_pow hm (frameTransition_contMDiff L t (fun i y ↦ (ht i y).1) i j).continuous
    ?_ hpow
  intro y
  rw [frameTransition_apply]
  exact div_ne_zero (ht i _).1 (ht j _).1

end ComplexGeometry.LineCocycle
