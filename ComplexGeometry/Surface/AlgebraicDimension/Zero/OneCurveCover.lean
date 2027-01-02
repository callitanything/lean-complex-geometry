module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveShearHolomorphic
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveNormal
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonTwoFrames
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Power.FlatPairNorm
import ComplexGeometry.LineBundle.Section.Power.HolomorphicCover
import ComplexGeometry.Manifold.Embedding.SliceAtlas
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveSmooth
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechFrame
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveWedgeDivisor
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # A punctured cover from a unique curve -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite Topology
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry
open LineCocycle
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S : Set X}

/-- A class VII surface with algebraic dimension and second Betti number zero,
and exactly one irreducible curve, has a punctured cover. -/
theorem IsClassVII.hasPuncturedCover_of_unique_irreducible_curve
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z → IsIrreducibleAnalyticSubset E Z → Z = S) :
    let _ : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let F := hS.reducedLine
  let s := hS.reducedSection
  have hr : F.IsReducedSection s S := hS.isReduced_reducedSection
  have hs : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hr.dense_nonzero.nonempty
    intro h0
    exact hx (congrFun (congrArg Subtype.val h0) x)
  have hsm := hS.smooth_of_classVII hi hVII ha hb
  have htrans : IsTransverseSection s := (hr.isDefiningSection hVII.1.dimension hsm).transverse
  obtain ⟨Y,htor⟩ := hS.exists_normal_torsion_of_classVII hi hVII ha hb hunique
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hbne,hall⟩ := hVII.exists_two_common_flat_frames hb
  obtain ⟨c₁,c₂,D,Q,hcover,hc₁,hc₂⟩ := hall F F
  let v := (moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm (integralHolomorphicClass E X 1 b)
  have hv : v ≠ 0 := by
    intro h0
    apply hbne
    have h := congrArg (moduleCohomologyEquiv 1 (trivialModuleIso E X)) h0
    simpa [v] using h
  obtain ⟨r,hrpos,hkill,hprev⟩ := hr.exists_minimal_power_killing hVII ha hb hs hsm hi.nonempty Y htor v hv
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
  have hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0 := by
    rw [hrep]
    exact hbne
  have hkill' : powerSectionCohomologyMap F s (q + 1) 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) = 0 := by
    rw [hrep]
    exact hkill
  have hprev' : powerSectionCohomologyMap F s q 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) ≠ 0 := by
    rw [hrep]
    simpa using hprev
  obtain ⟨c,hc⟩ := F.integral_power_cech_primitive_of_fixed_cover s (q + 1) U hu z hz hkill'
  obtain ⟨t,ht,hmatch⟩ := hr.exists_normal_frame_of_first_cech_primitive hVII.1.dimension
    hsm Y htor q U hU hu z hz c hc hprev'
  have hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient (q + 1) c i x ≠ 0 :=
    fun i x ↦ D.localPair_ne_zero s hr (q + 1) c Y t ht hmatch i x
  let Z : Set X := {x | s.val x = 0}
  have hZS : Z = S := Set.ext hr.eq_zero_iff
  have hsmZ : IsSmoothHypersurface ℂ E Z := hZS.symm ▸ hsm
  let := hsmZ.embeddedAtlas.chartedSpace
  let := hsmZ.embeddedAtlas.isManifold
  have hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : Z → X) := hsmZ.embeddedAtlas.contMDiff_val
  let k := finBasisOfFinrankEq ℂ E hVII.1.dimension
  have hw := D.primitiveGlobalWedge_nowhere_zero_of_normal_section k s (q + 1) c hj hc
    hVII.1.dimension hb ha hVII.irregularity_and_euler.2.2 hm hu hz (by omega) htrans hs hr hi.nonempty hunique
    Y t ht hmatch hperiod
  obtain ⟨y,hy⟩ := hi.nonempty
  have hy' : s.val y = 0 := (hr.eq_zero_iff y).mpr hy
  obtain ⟨x,hx⟩ := hr.dense_nonzero.nonempty
  have hnorm := D.norm_multiplier_ne_one_of_section_zero hm s x y hx hy'
  have hp := D.exists_shear_puncturedPlane_holomorphic_cover s (q + 1) (by omega) c hdisj hm hnorm hc k hw
  exact LineCocycle.IntegralFlatFrames.hasPuncturedCover_of_puncturedPlane k hp
end ComplexGeometry
