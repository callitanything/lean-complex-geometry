module

import ComplexGeometry.Divisor.LineBundle.LocalPower
import ComplexGeometry.Divisor.LineBundle.DivisorFrames
public import ComplexGeometry.Divisor.LineBundle.DivisorGenerator
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Divisor.LineBundle.DivisorTrivialization
import ComplexGeometry.LineBundle.Stalk.LineStalkPower
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars
import ComplexGeometry.Sheaf.Stalk.StalkSectionGlue

/-!
# Powers of sections and trivializations on the full divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite Oka.Transfer holomorphicGerms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {U : Opens X}
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- The power on the quotient is uniquely specified by taking powers
of arbitrary local lifts, with equality in the quotient stalk. -/
theorem existsUnique_divisorSection_power
    (u : moduleCohomology (divisorModule s K) 0) (n : ℕ) :
    ∃! v : moduleCohomology (divisorModule s (K.power n)) 0,
      ∀ (x : X) (a : holomorphicGerms E x), divisorGerm s K x a = cohomologyZeroGerm _ x u →
        divisorGerm s (K.power n) x (a ^ n) = cohomologyZeroGerm _ x v := by
  choose a ha using fun x ↦ surjective_divisorGerm s K x (cohomologyZeroGerm _ x u)
  let z (x : X) := divisorGerm s (K.power n) x (a x ^ n)
  have hz (x : X) : IsStalkSectionAt z x := by
    obtain ⟨V,hx,b,hb⟩ := exists_local_lift_divisorModule u x
    let c : (K.power n).sectionsOn V := (K.restrict V).powSection b n
    refine ⟨V,hx,(divisorProjection s (K.power n)).val.app (op V) c,fun y hy ↦ ?_⟩
    exact (divisorGerm_stalkEquiv_moduleGerm s hy c).symm.trans (by
      unfold c z
      rw [stalkEquiv_powSectionOn]
      exact divisorGerm_pow_eq_of_eq ((hb y hy).trans (ha y).symm) n)
  obtain ⟨v,hv⟩ := exists_cohomologyZeroGerm_of_forall_isStalkSectionAt hz
  refine ⟨v,fun x b hb ↦ (divisorGerm_pow_eq_of_eq (hb.trans (ha x).symm) n).trans
    (hv x).symm,fun w hw ↦ ?_⟩
  exact ext_cohomologyZeroGerm fun x ↦ (hw x (a x) (ha x)).symm.trans (hv x).symm

open scoped moduleStalk in
theorem isDivisorGenerator_pow {a : holomorphicGerms E x}
    (h : IsDivisorGenerator s (divisorGerm s K x a)) (n : ℕ) :
    IsDivisorGenerator s (divisorGerm s (K.power n) x (a ^ n)) := by
  by_cases hx : s.val x = 0
  · rw [divisorGerm_eq_smul x K s] at h
    have he := ((isDivisorGenerator_one K s x).eval_ne_zero_iff hx _).mpr h
    rw [IsDivisorGenerator.eval_smul_self] at he
    rw [divisorGerm_eq_smul x (K.power n) s]
    exact (isDivisorGenerator_one (K.power n) s x).smul_of_unit
      (((holomorphicGerms.isUnit_iff a).mpr he).pow n)
  · exact (isDivisorLine_divisorModule _ s).isDivisorGenerator_of_unit hx _

/-- A trivialization on the possibly nonreduced divisor gives a
trivialization of every nonnegative power on the same divisor. -/
theorem trivial_divisorModule_power
    (h : Nonempty (divisorStructureModule s ≅ divisorModule s K)) (n : ℕ) :
    Nonempty (divisorStructureModule s ≅ divisorModule s (K.power n)) := by
  obtain ⟨u,hu⟩ := (isDivisorLine_divisorModule K s).trivial_iff.mp h
  obtain ⟨v,hv,_⟩ := existsUnique_divisorSection_power u n
  refine (isDivisorLine_divisorModule _ s).trivial_iff.mpr ⟨v,fun x ↦ ?_⟩
  obtain ⟨a,ha⟩ := surjective_divisorGerm s K x (cohomologyZeroGerm _ x u)
  rw [← hv x a ha]
  exact isDivisorGenerator_pow (ha.symm ▸ hu x) n

end ComplexGeometry.LineCocycle
