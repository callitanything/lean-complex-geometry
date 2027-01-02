module

import ComplexGeometry.Divisor.Reduced.SmoothSupportCurve
import ComplexGeometry.Divisor.Multiplicity.DecreasingDivision
import ComplexGeometry.Divisor.Equation.DivisorClosure
public import ComplexGeometry.Divisor.Hypersurface.Cartier
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision

/-!
# Removing one smooth component with all its multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (G : Submonoid (PicardGroup E X))
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}

/-- If membership follows for divisors supported in a closed subset, it
also follows after adjoining a smooth curve whose class is in the monoid.
The curve may intersect the closed subset. -/
theorem mem_monoid_of_adjoin_curve {C T : Set X} (ht : IsClosed T)
    (hc : IsConnected C) (hC : IsSmoothHypersurface ℂ E C) (hG : (hC.line).picardClass ∈ G)
    (ih : ∀ {ι : Type u} {K : LineCocycle E X ι} {t : K.sections},
      Dense {x | t.val x ≠ 0} → {x | t.val x = 0} ⊆ T → K.picardClass ∈ G)
    (hd : Dense {x | s.val x ≠ 0}) (hz : {x | s.val x = 0} ⊆ C ∪ T) :
    L.picardClass ∈ G := by
  obtain ⟨a,ha⟩ := hc.nonempty
  generalize h : (L.multiplicityAt s a).toNat = m
  induction m using Nat.strong_induction_on generalizing ι L s with
  | ind m H =>
    by_cases h₀ : ∀ x ∈ C, s.val x = 0
    · obtain ⟨u,rfl⟩ := ((hC.isDefiningSection).dividesSection_iff).mpr h₀
      have hu := dense_nonzero_of_mapSections hd
      have hv : {x | u.val x = 0} ⊆ C ∪ T := by
        rw [zeroSet_mapSections] at hz
        exact subset_union_left.trans hz
      have hl := multiplicityAt_lt_of_mapSections hd ((hC.canonicalSection_zero_iff a).mpr ha)
      rw [h] at hl
      have he := H _ hl hu hv rfl
      rw [homLine,picardClass_tensor,picardClass_dual] at he
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using G.mul_mem hG he
    · apply ih hd
      obtain ⟨e⟩ := hC.nonempty_linearEquiv ⟨a, ha⟩
      have hr : 2 ≤ finrank ℂ E := by rw [e.finrank_eq]; simp [finrank_prod]
      rw [zeroSet_closure_of_finite hr (hC.finite_inter_zeroSet hc h₀)]
      exact closure_minimal (fun x hx ↦ (hz hx.1).resolve_left hx.2) ht

end LineCocycle

end ComplexGeometry
