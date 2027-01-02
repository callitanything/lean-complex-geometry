module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.DivisorWedge
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveSmooth
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiSingular
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Manifold.Embedding.SliceAtlas
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # The differential wedge for two class VII curves -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S T : Set X}
  (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
  (hiS : IsIrreducibleAnalyticSubset E S) (hiT : IsIrreducibleAnalyticSubset E T)
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
  (hne : S ≠ T) {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames hS.reducedLine U z m) (Q : IntegralFlatFrames hT.reducedLine U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)

include hiS hiT hVII ha hb hne in
/-- The global wedge of the two actual curve sections is nonzero. -/
theorem IsClassVII.two_curve_globalWedge_ne_zero (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    D.globalWedge Q hcover k hS.reducedSection hT.reducedSection ≠ 0 := by
  let s := hS.reducedSection
  let Z : Set X := {x | s.val x = 0}
  have hZS : Z = S := Set.ext hS.isReduced_reducedSection.eq_zero_iff
  have hsm : IsSmoothHypersurface ℂ E Z := hZS.symm ▸ hS.smooth_of_classVII hiS hVII ha hb
  let := hsm.embeddedAtlas.chartedSpace
  let := hsm.embeddedAtlas.isManifold
  have hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : Z → X) := hsm.embeddedAtlas.contMDiff_val
  have hd : IsDefiningSection s S := hS.isReduced_reducedSection.isDefiningSection hVII.1.dimension
    (hS.smooth_of_classVII hiS hVII ha hb)
  have hsne : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hS.isReduced_reducedSection.dense_nonzero.nonempty
    intro he
    exact hx (congrFun (congrArg Subtype.val he) x)
  obtain ⟨x,hx⟩ := hiS.nonempty
  obtain ⟨w,hw⟩ := hiT.nonempty
  have hsz : s.val x = 0 := hS.isReduced_reducedSection.eq_zero_iff x |>.mpr hx
  have htz : hT.reducedSection.val w = 0 := hT.isReduced_reducedSection.eq_zero_iff w |>.mpr hw
  have hdisj := hS.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hT hiS hiT hne
  apply D.globalWedge_ne_zero_of_divisor_period Q hcover k s hT.reducedSection hj
    hVII.1.dimension hb ha hVII.irregularity_and_euler.2.2 hm hu hz hd.transverse hsne ⟨x,hsz⟩
    ?_ ⟨w,htz⟩ hperiod
  intro y hy
  have hyS : y ∈ S := (hS.isReduced_reducedSection.eq_zero_iff y).mp hy
  intro htzero
  have hyT : y ∈ T := (hT.isReduced_reducedSection.eq_zero_iff y).mp htzero
  exact Set.disjoint_left.mp hdisj hyS hyT

end ComplexGeometry
