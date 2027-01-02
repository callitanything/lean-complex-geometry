module

import ComplexGeometry.Topology.Cohomology.Integral.PrimitiveReduction
import ComplexGeometry.LineBundle.Picard.Exponential
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Exponential.PrimitiveTorsion
import ComplexGeometry.LineBundle.Exponential.Range
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Trivializing a torsion line over a prescribed open set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X] [CompactSpace X]

/-- Dividing by the content of the character preserves the vanishing
condition because the target of restriction is a complex vector space. -/
theorem exists_torsion_trivialOn_of_integralPeriod {U : Opens X}
    {b : Hs (GX (TopCat.of X) ℤ) 1} (hb : integralHolomorphicClass E X 1 b ≠ 0)
    (hU : holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) 1
      (integralHolomorphicClass E X 1 b) = 0) {n : ℕ} (hn : 0 < n) :
    ∃ L : LineCocycle E X X, L.firstChern = 0 ∧ orderOf L.picardClass = n ∧
      (L.restrict U).IsTrivial := by
  let e := SingularEdge.sheaf (X := TopCat.of X) (locallyContractible_of_real_model E X) ℤ 1
  let j := singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1
  have hj : j (e b) = integralHolomorphicClass E X 1 b := by
    change integralHolomorphicClass E X 1 (e.symm (e b)) = _
    rw [AddEquiv.symm_apply_apply]
  have hb' : e b ≠ 0 := fun h ↦ hb (hj.symm.trans (by rw [h,map_zero]))
  obtain ⟨a,z,d,ha,hd,he⟩ := Singular.exists_primitive_multiple hb'
  let r := holomorphicCohomologyPullback (contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U)) 1
  have hr : r (j a) = 0 := by
    rw [← hj,he,map_zsmul,map_zsmul,← Int.cast_smul_eq_zsmul ℂ] at hU
    exact (smul_eq_zero.mp hU).resolve_left (Int.cast_ne_zero.mpr hd)
  let u := (n : ℂ)⁻¹ • j a
  obtain ⟨L,hL⟩ := PicardGroup.exists_presentation (PicardGroup.exponentialClass u)
  refine ⟨L,?_,?_,?_⟩
  · rw [← PicardGroup.chernClass_picardClass,hL, PicardGroup.chernClass_exponentialClass]
  · rw [hL]
    exact PicardGroup.orderOf_exponentialClass_div a z ha hn
  · apply (picardClass_eq_one_iff _).mp
    rw [restrict,← PicardGroup.pullback_picardClass,hL,← PicardGroup.exponentialClass_pullback]
    change PicardGroup.exponentialClass (r ((n : ℂ)⁻¹ • j a)) = 1
    rw [map_smul,hr,smul_zero,PicardGroup.exponentialClass_zero]

end ComplexGeometry.LineCocycle
