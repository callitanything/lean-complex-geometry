module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveWedgeCurve
import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveWedge
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Section.Power.FlatPairNorm
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodRestriction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.DivisorWedge

/-! # Nonvanishing of the Čech Jacobian on a one-curve surface -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry.LineCocycle
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι : Type*}
  {K : LineCocycle E X ι} {S : Set X}

omit [T2Space X] in
/-- A section nonzero on the unique irreducible curve is nowhere zero. -/
theorem section_nowhere_zero_of_unique_curve (u : K.sections)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (h : ∃ x ∈ S, u.val x ≠ 0) : ∀ y, u.val y ≠ 0 := by
  obtain ⟨x,hx,hux⟩ := h
  have hu : u ≠ 0 := by
    intro h0
    exact hux (congrFun (congrArg Subtype.val h0) x)
  let V := IsCompactDivisor.of_dense (K.dense_nonzero hu)
  intro y hy
  obtain ⟨C,hC⟩ := V.exists_component hy
  have he := hunique C.val (V.component C) C.property.1.1
  have hxC : x ∈ C.val := by rw [he]; exact hx
  exact hux (C.property.1.2 hxC)

namespace IntegralFlatFrames
variable {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (k : Basis (Fin 2) ℂ E) (s : F.sections)
  (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
  [ChartedSpace ℂ {x : X | s.val x = 0}]
  [IsManifold 𝓘(ℂ) ∞ {x : X | s.val x = 0}]
  (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : {x : X | s.val x = 0} → X))

include hj in
/-- The divisor period obstruction gives a nonzero Čech Jacobian on the curve. -/
theorem primitiveGlobalWedge_ne_zero_on_divisor
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hdim : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hnpos : 0 < n) (hn : ‖D.multiplier‖ ≠ 1) (htrans : IsTransverseSection s)
    (hs : s ≠ 0) (hS : ∃ x, s.val x = 0)
    (hne : ∀ (i : X) (x : D.cover i), s.val x.val = 0 → D.primitiveCoefficient n c i x ≠ 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    ∃ x, s.val x = 0 ∧ (D.primitiveGlobalWedge k s n c hc).val x ≠ 0 := by
  have hp := integralPeriod_restrict_real_ne_zero s hdim hb ha hχ hs hS
    (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) hperiod
  rw [BaseMap.pullConstant_coeff] at hp
  have hne' : ∀ b x, D.primitiveCurveCoefficient n c Subtype.val hj.continuous b x ≠ 0 := by
    intro b x
    exact hne b.val ⟨x.val.val,x.property⟩ x.val.property
  obtain ⟨b,hb'⟩ := D.primitiveGlobalWedge_ne_zero_on_curve_of_restricted_period k s n c
    Subtype.val hj hc hm hu hz hnpos hn htrans (fun b ↦ b.property) hne' hp
  exact ⟨b.val,b.property,hb'⟩
include hj in
/-- The Čech Jacobian has no zero when the transverse divisor is the unique curve. -/
theorem primitiveGlobalWedge_nowhere_zero_of_divisor_period
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hdim : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hnpos : 0 < n) (hn : ‖D.multiplier‖ ≠ 1) (htrans : IsTransverseSection s)
    (hs : s ≠ 0) (hS : ∃ x, s.val x = 0)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = {x | s.val x = 0})
    (hne : ∀ (i : X) (x : D.cover i), s.val x.val = 0 → D.primitiveCoefficient n c i x ≠ 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0 := by
  apply section_nowhere_zero_of_unique_curve _ hunique
  exact D.primitiveGlobalWedge_ne_zero_on_divisor k s n c hj hc hdim hb ha hχ hm hu hz
    hnpos hn htrans hs hS hne hperiod

include hj in
/-- The normal Čech section makes the Jacobian nowhere zero on a one-curve surface. -/
theorem primitiveGlobalWedge_nowhere_zero_of_normal_section {S : Set X}
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hdim : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hnpos : 0 < n) (htrans : IsTransverseSection s) (hs : s ≠ 0)
    (hr : F.IsReducedSection s S) (hS : S.Nonempty)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (Y : CompactNormalization E S)
    (t : ((F.power n).pullback Y.holomorphic).sections) (ht : ∀ y, t.val y ≠ 0)
    (hmatch : ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
      t.val y = (show (F.power n).sectionsOn (U i) from
        point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨Y.map y,hy⟩)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0 := by
  obtain ⟨y,hy⟩ := hS
  have hy' : s.val y = 0 := (hr.eq_zero_iff y).mpr hy
  obtain ⟨x,hx⟩ := (F.dense_nonzero hs).nonempty
  have hn : ‖D.multiplier‖ ≠ 1 := D.norm_multiplier_ne_one_of_section_zero hm s x y hx hy'
  have hS' : S = {x | s.val x = 0} := by
    ext x
    exact (hr.eq_zero_iff x).symm
  have hunique' : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = {x | s.val x = 0} := by
    intro Z hZ hi
    rw [← hS']
    exact hunique Z hZ hi
  have hne : ∀ (i : X) (x : D.cover i), s.val x.val = 0 → D.primitiveCoefficient n c i x ≠ 0 := by
    intro i x hx'
    exact (D.localPair_ne_zero s hr n c Y t ht hmatch i x).resolve_left
      (fun h ↦ h ((D.coefficient_eq_zero_iff s i x).mpr hx'))
  exact D.primitiveGlobalWedge_nowhere_zero_of_divisor_period k s n c hj hc hdim hb ha hχ
    hm hu hz hnpos hn htrans hs ⟨y,hy'⟩ hunique' hne hperiod

end IntegralFlatFrames
end ComplexGeometry.LineCocycle
