module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.NormalRestriction
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveEffective
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Normalization.CompactNormalization
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Normal torsion for a unique smooth curve
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ : Type} {F : LineCocycle E X ι} {T : LineCocycle E X κ}
  {s : F.sections} {S : Set X}

private theorem torsion_of_power_relation {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (x y : G) (n : ℤ) (k : ℕ) (hk : k ≠ 0)
    (hx : ¬ IsOfFinOrder x) (hf : f x = 1) (h : x ^ k = y ^ n) : IsOfFinOrder (f y) := by
  have hn : n ≠ 0 := by
    intro hn
    subst n
    apply hx
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨k, Nat.pos_of_ne_zero hk, by simpa using h⟩
  apply isOfFinOrder_iff_zpow_eq_one.mpr
  refine ⟨n, hn, ?_⟩
  have hh := congrArg f h
  simpa only [map_pow, map_zpow, hf, one_pow] using hh.symm

omit [T2Space X] in
private theorem torsion_of_effective
    (hr : F.IsReducedSection s S) (hS : IsAnalyticHypersurface E S)
    (hi : IsIrreducibleAnalyticSubset E S)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (Y : CompactNormalization E S) (htinf : ¬ IsOfFinOrder T.picardClass)
    (ht : (T.pullback Y.holomorphic).IsTrivial) (u : T.sections) (hu : u ≠ 0) :
    (F.pullback Y.holomorphic).IsTorsion := by
  obtain ⟨n,e,he⟩ := hr.exists_powerIso_of_unique_curve hS hi hunique hu
  let f := PicardGroup.pullback Y.holomorphic
  have hf : f T.picardClass = 1 := by
    rw [PicardGroup.pullback_picardClass, picardClass_eq_one_iff]
    exact ht
  have hh : T.picardClass = F.picardClass ^ (n : ℤ) := by
    rw [← picardClass_power]
    exact e.picardClass_eq.symm
  rw [isTorsion_iff_isOfFinOrder]
  change IsOfFinOrder (f F.picardClass)
  exact torsion_of_power_relation f T.picardClass F.picardClass n 1 (by decide) htinf hf
    (by simpa only [pow_one] using hh)

/-- A topologically trivial line of infinite order that is trivial on the
unique smooth curve forces the normal line of that curve to be torsion. -/
theorem IsReducedSection.normal_isTorsion_of_infinite_order
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hsm : IsSmoothHypersurface ℂ E S)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (Y : CompactNormalization E S) (htinf : ¬ IsOfFinOrder T.picardClass)
    (hc : T.firstChern = 0) (ht : (T.pullback Y.holomorphic).IsTrivial) :
    (F.pullback Y.holomorphic).IsTorsion := by
  by_cases hT : Subsingleton T.sections
  · by_cases hTi : Subsingleton (T.power (-1)).sections
    · have hci : (T.power (-1)).firstChern = 0 := by
        rw [firstChern_power, hc, smul_zero]
      have hti : ((T.power (-1)).pullback Y.holomorphic).IsTrivial := by
        rw [pullback_power]
        exact (T.pullback Y.holomorphic).isTrivial_power ht (-1)
      obtain ⟨u,hu⟩ := hr.exists_adjoint_section_of_trivial_pullback d hb hχ hs hsm
        hi.nonempty Y hT hc ht
      obtain ⟨v,hv⟩ := hr.exists_adjoint_section_of_trivial_pullback d hb hχ hs hsm
        hi.nonempty Y hTi hci hti
      obtain ⟨n,en,hen⟩ := hr.exists_powerIso_of_unique_curve hS hi hunique hu
      obtain ⟨m,em,hem⟩ := hr.exists_powerIso_of_unique_curve hS hi hunique hv
      have h₁ : F.picardClass ^ n = (canonicalLine E X).picardClass * F.picardClass *
          T.picardClass⁻¹ := by
        have h := en.picardClass_eq
        simpa only [picardClass_power, zpow_natCast, homLine, picardClass_tensor,
          zpow_neg_one, mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc] using h
      have h₂ : F.picardClass ^ m = (canonicalLine E X).picardClass * F.picardClass *
          T.picardClass := by
        have h := em.picardClass_eq
        simpa only [picardClass_power, zpow_natCast, homLine, picardClass_tensor,
          zpow_neg_one, mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc] using h
      have heq : T.picardClass ^ 2 = F.picardClass ^ ((m : ℤ) - n) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, h₂, h₁]
        simp only [mul_inv_rev, inv_inv]
        calc
          T.picardClass ^ 2 = T.picardClass * T.picardClass := by rw [pow_two]
          _ = ((canonicalLine E X).picardClass * (canonicalLine E X).picardClass⁻¹) *
              (F.picardClass * F.picardClass⁻¹) * (T.picardClass * T.picardClass) := by simp
          _ = _ := by ac_rfl
      let f := PicardGroup.pullback Y.holomorphic
      have hf : f T.picardClass = 1 := by
        rw [PicardGroup.pullback_picardClass, picardClass_eq_one_iff]
        exact ht
      rw [isTorsion_iff_isOfFinOrder]
      exact torsion_of_power_relation f T.picardClass F.picardClass ((m : ℤ) - n) 2 (by decide) htinf hf heq
    · let : Nontrivial (T.power (-1)).sections := not_subsingleton_iff_nontrivial.mp hTi
      obtain ⟨u,hu⟩ := exists_ne (0 : (T.power (-1)).sections)
      apply torsion_of_effective hr hS hi hunique Y _ _ u hu
      · simpa only [picardClass_power, zpow_neg_one, isOfFinOrder_inv_iff] using htinf
      · rw [pullback_power]
        exact (T.pullback Y.holomorphic).isTrivial_power ht (-1)
  · let : Nontrivial T.sections := not_subsingleton_iff_nontrivial.mp hT
    obtain ⟨u,hu⟩ := exists_ne (0 : T.sections)
    exact torsion_of_effective hr hS hi hunique Y htinf ht u hu

end ComplexGeometry.LineCocycle
