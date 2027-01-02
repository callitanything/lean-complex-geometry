module

import ComplexGeometry.Sheaf.Period.Rational.CharacterClass
public import ComplexGeometry.Sheaf.Period.Rational.LatticeClass
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Cohomology.Cech.RationalCharacter

/-!
# Real independence detected by two integral coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular

variable {J : Type} [Fintype J] [DecidableEq J]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type} {U : ι → Opens X}

theorem linearIndependent_rationalCechClass_of_axes
    (hu : iSup U = ⊤) {t : A (GX (TopCat.of X) (J → ℤ)) U 1}
    (ht : d (GX (TopCat.of X) (J → ℤ)) U 1 t = 0)
    {u : J → Hs (GX (TopCat.of X) ℤ) 1}
    (he : kappa (GX (TopCat.of X) (J → ℤ)) 1 hu (cl t ht) = integralTupleClass u)
    (hi : LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (u i)))
    (x y : (J → ℤ) →+ ℚ) {i j : J}
    (hyi : y (Pi.single i 1) ≠ 0)
    (hxj : x (Pi.single j 1) ≠ 0) (hyj : y (Pi.single j 1) = 0) :
    LinearIndependent ℝ
      ![rationalCechClass E hu (characterCochain x t) (characterCochain_closed x ht),
        rationalCechClass E hu (characterCochain y t) (characterCochain_closed y ht)] := by
  rw [rationalCechClass_character hu ht he x,rationalCechClass_character hu ht he y]
  let v (k : J) := integralHolomorphicClass E X 1 (u k)
  refine linearIndependent_fin2.mpr ⟨?_,fun a ha ↦ ?_⟩
  · intro hz
    have h := Fintype.linearIndependent_iff.mp hi (fun k ↦ (y (Pi.single k 1) : ℝ)) hz i
    exact hyi (Rat.cast_eq_zero.mp h)
  · change a • (∑ k, (y (Pi.single k 1) : ℝ) • v k) =
      ∑ k, (x (Pi.single k 1) : ℝ) • v k at ha
    have hh : (∑ k, (a * (y (Pi.single k 1) : ℝ) - (x (Pi.single k 1) : ℝ)) • v k) = 0 := by
      simp only [sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum,ha,sub_self]
    have h := Fintype.linearIndependent_iff.mp hi _ hh j
    simp [hyj,hxj] at h

end ComplexGeometry
