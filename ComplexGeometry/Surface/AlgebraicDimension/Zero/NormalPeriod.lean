module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodDimension
import ComplexGeometry.LineBundle.Exponential.Kernel
import ComplexGeometry.LineBundle.Exponential.Range
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods

/-!
# A topologically trivial line with a trivial restriction to a genus-one curve
-/

@[expose] public noncomputable section

open Function Set Module

namespace ComplexGeometry

private theorem exists_preimage_outside_of_independent {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Surjective f) (U : Submodule ℝ V)
    (hU : finrank ℝ U ≤ 1) (w : Fin 2 → W) (hw : LinearIndependent ℝ w) :
    ∃ (v : V) (i : Fin 2), v ∉ U ∧ f v = w i := by
  have hmap : finrank ℝ (U.map f) ≤ 1 := (Submodule.finrank_map_le f U).trans hU
  have hi : ∃ i, w i ∉ U.map f := by
    by_contra hn
    push Not at hn
    have hsub : Submodule.span ℝ (range w) ≤ U.map f := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact hn i
    have hle := (Submodule.finrank_mono hsub).trans hmap
    rw [finrank_span_eq_card hw, Fintype.card_fin] at hle
    omega
  obtain ⟨i,hi⟩ := hi
  obtain ⟨v,hv⟩ := hf (w i)
  refine ⟨v,i,?_,hv⟩
  intro h
  exact hi ⟨v,h,hv⟩

open CategoryTheory Opposite TopologicalSpace IsManifold
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped ContDiff Manifold Topology

private theorem exponential_not_finite_of_nonreal {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    [T2Space X] [CompactSpace X] (v : holomorphicCohomology E X 1)
    (hv : v ∉ realPeriodImage E X 1) : ¬ IsOfFinOrder (PicardGroup.exponentialClass v) := by
  intro ht
  obtain ⟨n,hn,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hz : n • v ∈ (PicardGroup.exponential E X).ker := by
    change (PicardGroup.exponential E X) (n • v) = 0
    rw [map_nsmul]
    change Additive.ofMul (PicardGroup.exponentialClass v ^ n) = Additive.ofMul 1
    exact congrArg Additive.ofMul hpow
  rw [PicardGroup.ker_exponential] at hz
  obtain ⟨a,ha⟩ := hz
  let e := SingularEdge.sheaf (X := TopCat.of X) (locallyContractible_of_real_model E X) ℤ 1
  have hmem : n • v ∈ realPeriodImage E X 1 := by
    rw [← ha]
    have hi := integralHolomorphicClass_mem_realPeriodImage E X 1 (e.symm a)
    have he : singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1
        (e (e.symm a)) = integralHolomorphicClass E X 1 (e.symm a) := by
      change integralHolomorphicClass E X 1 (e.symm (e (e.symm a))) = _
      rw [AddEquiv.symm_apply_apply]
    rw [AddEquiv.apply_symm_apply] at he
    rwa [he]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' := (realPeriodImage E X 1).smul_mem (n : ℝ)⁻¹ hmem
  simp only [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn0] at h'
  exact hv h'

/-- If the first Betti number and irregularity are one, every holomorphic map
from a genus-one curve pulls back some topologically trivial line of infinite
order to a trivial line. -/
theorem exists_infinite_order_line_trivial_on_genus_one {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B]
    {p : B → X} (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : firstBettiNumber X = 1) (hg : curveGenus B = 1) :
    ∃ T : LineCocycle E X X, ¬ IsOfFinOrder T.picardClass ∧ T.firstChern = 0 ∧
      (T.pullback hp).IsTrivial := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  let : FiniteDimensional ℂ (holomorphicCohomology ℂ B 1) :=
    (isCoherent_structureSheaf (E := ℂ) (M := B)).finiteDimensional_cohomology 1
  let U := realPeriodImage E X 1
  have hU : finrank ℝ U = 1 := by
    have h := finrank_realPeriodImage_one E X
    rw [hb] at h
    exact_mod_cast h
  have htotal : finrank ℝ (holomorphicCohomology E X 1) = 2 := by
    rw [finrank_real_of_complex, hq]
  have hUtop : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top, htotal] at hU
    omega
  have hvexists : ∃ v, v ∉ U := by
    by_contra h
    apply hUtop
    apply eq_top_iff.mpr
    intro v hv
    exact Classical.not_not.mp (fun hn ↦ h ⟨v,hn⟩)
  let f := holomorphicCohomologyPullback hp 1
  have hy : finrank ℂ (holomorphicCohomology ℂ B 1) = 1 := by
    rw [← curveGenus_eq_finrank_holomorphicCohomology, hg]
  have hperiod : ((2 : ℕ) : ℕ∞) ≤ firstBettiNumber B := by
    rw [firstBettiNumber_eq_two_mul_curveGenus, hg]
  obtain ⟨a,ha⟩ := exists_independent_integral_periods ℂ hperiod
  have hv : ∃ v : holomorphicCohomology E X 1, v ∉ U ∧
      PicardGroup.exponentialClass (f v) = 1 := by
    by_cases hf : f = 0
    · obtain ⟨v,hv⟩ := hvexists
      refine ⟨v,hv,?_⟩
      rw [hf, LinearMap.zero_apply, PicardGroup.exponentialClass_zero]
    · have hsurj : Surjective f := surjective_of_ne_zero_of_finrank_eq_one hy hf
      obtain ⟨v,i,hv,hfi⟩ := exists_preimage_outside_of_independent
        (f.restrictScalars ℝ) hsurj U hU.le
        (fun i ↦ integralHolomorphicClass ℂ B 1 (a i)) ha
      refine ⟨v,hv,?_⟩
      change f v = _ at hfi
      rw [hfi]
      let e := SingularEdge.sheaf (X := TopCat.of B) (locallyContractible_of_real_model ℂ B) ℤ 1
      have he : singularToHolomorphic ℂ B (Int.castRingHom ℂ).toAddMonoidHom 1 (e (a i)) =
          integralHolomorphicClass ℂ B 1 (a i) := by
        change integralHolomorphicClass ℂ B 1 (e.symm (e (a i))) = _
        rw [AddEquiv.symm_apply_apply]
      rw [← he]
      exact PicardGroup.exponentialClass_integral _
  obtain ⟨v,hv,hvexp⟩ := hv
  obtain ⟨T,hT⟩ := PicardGroup.exists_presentation (PicardGroup.exponentialClass v)
  refine ⟨T,?_,?_,?_⟩
  · rw [hT]
    exact exponential_not_finite_of_nonreal v hv
  · rw [← PicardGroup.chernClass_picardClass,hT,PicardGroup.chernClass_exponentialClass]
  · apply (LineCocycle.picardClass_eq_one_iff _).mp
    rw [← PicardGroup.pullback_picardClass,hT,← PicardGroup.exponentialClass_pullback]
    exact hvexp

end ComplexGeometry
