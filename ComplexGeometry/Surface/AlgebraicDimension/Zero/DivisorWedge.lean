module
import ComplexGeometry.LineBundle.Section.Power.FlatPeriodWedge
import ComplexGeometry.LineBundle.Section.Power.FlatPairNorm
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodRestriction
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # A nonzero global wedge from the divisor period obstruction -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)
  (s : L.sections) (t : K.sections)
  [ChartedSpace ℂ {x : X | s.val x = 0}]
  [IsManifold 𝓘(ℂ) ∞ {x : X | s.val x = 0}]
  (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : {x : X | s.val x = 0} → X))

include hj in
/-- The divisor period obstruction forces the global wedge to be nonzero. -/
theorem globalWedge_ne_zero_of_divisor_period
    (hdim : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (htrans : IsTransverseSection s) (hs : s ≠ 0) (hS : ∃ x, s.val x = 0)
    (ht : ∀ x, s.val x = 0 → t.val x ≠ 0) (hT : ∃ x, t.val x = 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    D.globalWedge Q hcover k s t ≠ 0 := by
  obtain ⟨x,hx⟩ := hS
  obtain ⟨w,hw⟩ := hT
  have hn : ‖Q.multiplier‖ ≠ 1 := Q.norm_multiplier_ne_one_of_section_zero hm t x w (ht x hx) hw
  have hp := integralPeriod_restrict_real_ne_zero s hdim hb ha hχ hs ⟨x,hx⟩
    (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) hperiod
  rw [BaseMap.pullConstant_coeff] at hp
  apply D.globalWedge_ne_zero_of_restricted_period Q hcover k s t Subtype.val hj hm hu hz htrans
    (fun b ↦ b.property) (fun b ↦ ht b.val b.property) hn
  exact hp

end ComplexGeometry.LineCocycle.IntegralFlatFrames
