module
import ComplexGeometry.Divisor.Weight.WeightedPicard
import ComplexGeometry.Surface.Elliptic.Canonical.FibrationFormula
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberValues
import ComplexGeometry.LineBundle.Picard.Order

/-! # Two primitive fibers in the canonical bundle formula -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle CurveDivisor CategoryTheory

section SparseProduct

variable {B G : Type*} [CommMonoid G] (S : Set B) (hfin : S.Finite) (a b : B)
  (hab : a ≠ b) (hsub : S ⊆ {a,b}) (f : B → G) (hout : ∀ x ∉ S, f x = 1)

include hfin hab hsub hout in
/-- A product supported at two points contains exactly those two factors. -/
private theorem finite_product_two :
    let := hfin.fintype
    (∏ x : S, f x.val) = f a * f b := by
  classical
  let := hfin.fintype
  have hle : hfin.toFinset ⊆ ({a,b} : Finset B) := by
    intro x hx
    exact Finset.mem_insert.mpr (by simpa using hsub (by simpa using hx))
  calc
    (∏ x : S, f x.val) = ∏ x ∈ hfin.toFinset, f x := by
      exact (Finset.prod_subtype _ (fun _ ↦ by simp) f).symm
    _ = ∏ x ∈ ({a,b} : Finset B), f x := by
      apply Finset.prod_subset hle
      intro x hx hx'
      exact hout x (by simpa using hx')
    _ = f a * f b := by simp [hab]

end SparseProduct

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
  (hg : curveGenus B = 0) (hχ : structureEulerChar E X = 0)
  (a b : B) (hab : a ≠ b)
  (hsub : multipleFiberValues f.holomorphic f.surjective ⊆ {a,b})

include hm hg hχ hab hsub in
/-- The primitive fibers over two values containing all multiple fibers are anticanonical. -/
theorem IsEllipticFibration.twoPrimitiveFibers_anticanonical :
    ((canonicalLine E X).tensor ((primitiveFiberLine f.holomorphic f.surjective a).tensor
      (primitiveFiberLine f.holomorphic f.surjective b))).IsTrivial := by
  classical
  let pF := f.holomorphic
  let hs := f.surjective
  let S := multipleFiberValues pF hs
  let hS := finite_multipleFiberValues pF hs
  let := hS.fintype
  let P (c : B) : PicardGroup E X := (primitiveFiberLine pF hs c).picardClass
  let n (c : B) : ℕ := fiberMultiplicity pF hs c
  have hn (c : B) : 0 < n c := fiberMultiplicity_pos pF hs c
  have hprod : (multipleFiberLine pF hs).picardClass = P a ^ (n a - 1) * P b ^ (n b - 1) := by
    rw [multipleFiberLine, picardClass_weightedTensor]
    change (∏ c : S, P c.val ^ (n c.val - 1)) = _
    apply finite_product_two S hS a b hab hsub (fun c ↦ P c ^ (n c - 1))
    intro c hc
    have hn1 : n c = 1 := by
      have hh : ¬ 1 < n c := hc
      have hp := hn c
      omega
    simp [hn1]
  obtain ⟨R,_,_,hdeg,⟨iso⟩,_⟩ := f.exists_canonical_formula hm
  let A := R.homLine (canonicalLine ℂ B)
  have hdegA : A.degree = -2 := by dsimp [A]; rw [hdeg, hg, hχ]; norm_num
  let Pa := line (point a)
  let Pb := line (point b)
  have hda : Pa.degree = 1 := (isPointSection a).degree_eq_one
  have hdb : Pb.degree = 1 := (isPointSection b).degree_eq_one
  have htriv : (A.tensor (Pa.tensor Pb)).IsTrivial := by
    apply (isTrivial_iff_degree_eq_zero_of_genus_zero hg).mpr
    simp [degree_tensor, hdegA, hda, hdb]
  have hbase : A.picardClass * (Pa.picardClass * Pb.picardClass) = 1 := by
    simpa only [picardClass_tensor] using (picardClass_eq_one_iff _).mpr htriv
  have hbase' := congrArg (PicardGroup.pullback pF) hbase
  simp only [map_mul, map_one, PicardGroup.pullback_picardClass] at hbase'
  have hpull (c : B) : ((line (point c)).pullback pF).picardClass = P c ^ n c := by
    have he := (primitiveFiberLine_power pF hs c).choose.picardClass_eq
    rw [picardClass_power, zpow_natCast] at he
    exact he
  change ((canonicalLine E X).tensor ((primitiveFiberLine pF hs a).tensor
    (primitiveFiberLine pF hs b))).IsTrivial
  apply (picardClass_eq_one_iff _).mp
  rw [picardClass_tensor, picardClass_tensor]
  have hK := iso.picardClass_eq.symm
  rw [picardClass_tensor, hprod] at hK
  rw [hK]
  change ((A.pullback pF).picardClass * (P a ^ (n a - 1) * P b ^ (n b - 1))) *
    (P a * P b) = 1
  calc
    _ = (A.pullback pF).picardClass * ((P a ^ (n a - 1) * P a) * (P b ^ (n b - 1) * P b)) := by ac_rfl
    _ = (A.pullback pF).picardClass * (P a ^ n a * P b ^ n b) := by
      rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (hn a), Nat.sub_add_cancel (hn b)]
    _ = (A.pullback pF).picardClass * ((Pa.pullback pF).picardClass * (Pb.pullback pF).picardClass) := by rw [hpull a, hpull b]
    _ = 1 := hbase'
end ComplexGeometry
