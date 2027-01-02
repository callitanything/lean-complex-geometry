module

import ComplexGeometry.Algebra.AbelianGroup.CommonMultiple
public import ComplexGeometry.Divisor.Meridian.TransverseMeridian
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Log.Section.SectionLogs
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
import ComplexGeometry.Divisor.Meridian.TransversePeriods
import ComplexGeometry.LineBundle.Log.LogChern
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods

/-!
# Independent meridians for finitely many lines with torsion Chern classes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [T2Space M] [ParacompactSpace M] [Finite J]
  (ht : ∀ i, ∃ n : ℕ, 0 < n ∧ n • (L i).firstChern = 0)
  (hV : ∀ x ∈ V, ∀ i, (s i).val x ≠ 0)

include ht hV

theorem exists_logClasses_of_torsion_firstChern :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ∀ i, ((L i).power n).LogAtlas,
      Nonempty (∀ i, (c i).SectionLogs ((L i).powSection (s i) n).val V) := by
  classical
  obtain ⟨n,hn,_,he⟩ := exists_common_positive_multiple
    (0 : ℤ →+ ANNS.AlgebraicTopology.SingularCohomology M ℤ 2) (fun i ↦ (L i).firstChern)
    (fun i ↦ by obtain ⟨n,hn,h⟩ := ht i; exact ⟨n,hn,0,h.symm⟩)
  have hc (i : J) : Nonempty ((L i).power n).LogAtlas := by
    rw [nonempty_logAtlas_iff_firstChern_eq_zero,firstChern_power,natCast_zsmul]
    exact (he i).symm
  let c : ∀ i, ((L i).power n).LogAtlas := fun i ↦ (hc i).some
  refine ⟨n,hn,c,⟨fun i ↦ ((c i).nonempty_sectionLogs_of_section _ ?_).some⟩⟩
  intro x hx
  simpa only [powSection_apply] using pow_ne_zero n (hV x hx i)

theorem linearIndependent_meridians_of_torsion_firstChern (u : J → FirstHomology V)
    (hu : ∀ i, u i ∈ transverseMeridians L s V i) :
    LinearIndependent ℚ (fun i ↦ IntegralHomology.toRational V 1 (u i)) := by
  obtain ⟨n,hn,c,⟨a⟩⟩ := exists_logClasses_of_torsion_firstChern ht hV
  apply Singular.linearIndependent_of_diagonal_periods (fun i ↦ (a i).singularClass) u
  · intro i
    change (a i).periods (u i) ≠ 0
    rw [periods_transverseMeridian a (hu i)]
    exact neg_ne_zero.mpr (by exact_mod_cast hn.ne')
  · intro i j hij
    exact periods_transverseMeridian_of_ne a (hu j) hij

end ComplexGeometry.LineCocycle
