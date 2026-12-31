module
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames

/-!
# Norms of integral flat frame transitions
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*} {L : LineCocycle E X ι}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m)

/-- The norm of the frame transition has no ambiguity from roots of unity. -/
theorem norm_frameTransition (hm : 0 < m) (i j : X)
    (y : (D.cover i ⊓ D.cover j : Opens X)) :
    ‖frameTransition L D.frame i j y‖ =
      ‖D.multiplier‖ ^ refinedIntegralTransition U D.cover D.refines z i j y := by
  let n := refinedIntegralTransition U D.cover D.refines z i j y
  have hpow := congrArg norm (D.power_transition i j y)
  rw [norm_pow, norm_zpow] at hpow
  have he : ‖D.multiplier‖ ^ ((m : ℤ) * n) = (‖D.multiplier‖ ^ n) ^ m := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  change ‖frameTransition L D.frame i j y‖ ^ m = ‖D.multiplier‖ ^ ((m : ℤ) * n) at hpow
  rw [he] at hpow
  exact (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hm.ne').mp hpow

end ComplexGeometry.LineCocycle.IntegralFlatFrames
