module

import ComplexGeometry.Divisor.Meridian.TransverseSpan
import ComplexGeometry.Divisor.Meridian.TransversePeriods
import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.LineBundle.Chern.Basic
import ComplexGeometry.LineBundle.Log.LogChern

/-!
# Integral meridians when the component classes vanish

This form applies to principal divisors on noncompact spaces.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι : J → Type*} {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [Finite J] [PreconnectedSpace M] [T2Space M] [ParacompactSpace M]

theorem exists_basis_transverseMeridians_of_firstChern_eq_zero
    [Subsingleton (FirstHomology M)]
    (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
    (hn : (V : Set M).Nonempty)
    (hc : ∀ i, IsConnected (transverseLocus L s i))
    (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))
    (hc₁ : ∀ i, (L i).firstChern = 0) :
    ∃ b : Module.Basis J ℤ (FirstHomology V), ∀ i, b i ∈ transverseMeridians L s V i := by
  classical
  obtain ⟨u, hu, hspan⟩ := exists_transverseMeridians_span hv hn hc hd
  have hc' (i : J) : Nonempty (((L i).power (1 : ℕ)).LogAtlas) := by
    apply ((L i).power (1 : ℕ)).nonempty_logAtlas_iff_firstChern_eq_zero.mpr
    rw [(L i).firstChern_power, hc₁ i, smul_zero]
  let c : ∀ i, ((L i).power (1 : ℕ)).LogAtlas := fun i ↦ (hc' i).some
  have ha (i : J) : Nonempty ((c i).SectionLogs ((L i).powSection (s i) 1).val V) := by
    apply (c i).nonempty_sectionLogs_of_section
    intro x hx
    simpa only [powSection_apply, pow_one] using (hv x).mp hx i
  let a : ∀ i, (c i).SectionLogs ((L i).powSection (s i) 1).val V := fun i ↦ (ha i).some
  have hlin : LinearIndependent ℤ u := by
    apply linearIndependent_iff'.mpr
    intro S b hsum i hi
    have h := congrArg (a i).periods hsum
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    have he : (∑ j ∈ S, b j * (a i).periods (u j)) = -b i := by
      calc
        _ = b i * (a i).periods (u i) := by
          apply Finset.sum_eq_single i
          · intro j hj hji
            rw [periods_transverseMeridian_of_ne a (hu j) (Ne.symm hji), mul_zero]
          · intro hnot
            exact (hnot hi).elim
        _ = -b i := by rw [periods_transverseMeridian a (hu i)]; simp
    rw [he] at h
    exact neg_eq_zero.mp h
  refine ⟨Module.Basis.mk hlin (by rw [hspan]), ?_⟩
  intro i
  simpa only [Module.Basis.mk_apply] using hu i

end ComplexGeometry.LineCocycle
