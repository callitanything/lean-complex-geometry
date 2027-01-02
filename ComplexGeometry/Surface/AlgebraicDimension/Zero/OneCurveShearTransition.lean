module
public import ComplexGeometry.LineBundle.Section.Power.ShearAction
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveLocalPair
import ComplexGeometry.LineBundle.Section.Power.IntegralFlatNorm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # The shear transitions of the Čech coordinate pair -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The common multiplier degree on an overlap is the given integral cocycle value. -/
theorem pairedFrameTransition_degree (hm : 0 < m) (hn : ‖D.multiplier‖ ≠ 1)
    (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 D.multiplier D.multiplier_ne_zero) m (pairedFrameTransition D D rfl i j y) =
        refinedIntegralTransition U D.cover D.refines z i j y := by
  apply (zpow_right_injective₀ (norm_pos_iff.mpr D.multiplier_ne_zero) hn)
  calc
    ‖D.multiplier‖ ^ commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 D.multiplier D.multiplier_ne_zero) m (pairedFrameTransition D D rfl i j y) =
        ‖frameTransition F D.frame i j y‖ := by
          simpa [pairedFrameTransition] using
            (commonMultiplierDegree_norm (Units.mk0 D.multiplier D.multiplier_ne_zero)
              (Units.mk0 D.multiplier D.multiplier_ne_zero) hm (pairedFrameTransition D D rfl i j y)).symm
    _ = ‖D.multiplier‖ ^ refinedIntegralTransition U D.cover D.refines z i j y := D.norm_frameTransition hm i j y
variable (s : F.sections) (n : ℕ) (hn : 0 < n)
  (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)

/-- The zero-free local Čech coordinate pair takes values in the punctured plane. -/
def primitivePuncturedChart
    (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)
    (i : X) (x : D.cover i) : PuncturedComplexPair :=
  ⟨(D.coefficient s i x,D.primitiveCoefficient n c i x), by
    intro h
    have h₁ : D.coefficient s i x = 0 := congrArg Prod.fst h
    have h₂ : D.primitiveCoefficient n c i x = 0 := congrArg Prod.snd h
    exact (hdisj i x).elim (fun h ↦ h h₁) (fun h ↦ h h₂)⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Each Čech coordinate pair is continuous. -/
theorem primitivePuncturedChart_continuous
    (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)
    (i : X) : Continuous (D.primitivePuncturedChart s n c hdisj i) := by
  apply Continuous.subtype_mk
  exact (D.coefficient_contMDiff s i).continuous.prodMk (D.primitiveCoefficient_contMDiff n c i).continuous

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The shear action takes the first local coordinate pair to the second on every overlap. -/
theorem primitivePuncturedChart_change
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    let q := pairedFrameTransition D D rfl i j y
    shearComplexPair q.val.1
      (commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
        (Units.mk0 D.multiplier D.multiplier_ne_zero) m q) n hn
      (D.primitivePuncturedChart s n c hdisj i (Opens.inclusion inf_le_left y)) =
      D.primitivePuncturedChart s n c hdisj j (Opens.inclusion inf_le_right y) := by
  apply Subtype.ext
  apply Prod.ext
  · change frameTransition F D.frame i j y * D.coefficient s i (Opens.inclusion inf_le_left y) = _
    exact (D.coefficient_change s i j y).symm
  · change frameTransition F D.frame i j y ^ n *
      (D.primitiveCoefficient n c i (Opens.inclusion inf_le_left y) +
        (commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
          (Units.mk0 D.multiplier D.multiplier_ne_zero) m (pairedFrameTransition D D rfl i j y) : ℂ) *
          D.coefficient s i (Opens.inclusion inf_le_left y) ^ n) = _
    rw [D.pairedFrameTransition_degree hm ha i j y]
    exact (D.primitiveCoefficient_change s n c hc i j y).symm

end ComplexGeometry.LineCocycle.IntegralFlatFrames
