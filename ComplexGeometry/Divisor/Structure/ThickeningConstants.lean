module

public import ComplexGeometry.Divisor.Structure.ThickeningRestriction
public import ComplexGeometry.Curve.Divisor.Section.DivisorUnit

/-!
# When the successive infinitesimal neighbourhoods have only constant functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (s : L.sections)

theorem existsUnique_constant_of_finrank_one (hx : ∃ x, s.val x = 0)
    (h : finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1)
    (v : moduleCohomology (divisorStructureModule s) 0) :
    ∃! c : ℂ, c • divisorOne s = v := by
  obtain ⟨x,hx⟩ := hx
  have hn := divisorOne_ne_zero s hx
  have he := (finrank_eq_one_iff_of_ne_zero _ hn).mp h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (he.ge (show v ∈ ⊤ from Submodule.mem_top))
  exact ⟨c,hc,fun _ hd ↦ smul_left_injective ℂ hn (hd.trans hc.symm)⟩

theorem finrank_divisorStructure_powSection (hs : Dense {x | s.val x ≠ 0})
    (hx : ∃ x, s.val x = 0) (r : ℕ) (hr : 0 < r)
    (h₀ : finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1)
    (h : ∀ j : ℕ, 0 < j → j < r →
      Subsingleton (moduleCohomology (divisorModule s (L.power (-(j : ℤ)))) 0)) :
    finrank ℂ (moduleCohomology (divisorStructureModule (L.powSection s r)) 0) = 1 := by
  have hv (j : ℕ) (hj : 0 < j) (hjr : j < r) : Subsingleton
      (moduleCohomology (divisorModule s ((L.power j).homLine (LineCocycle.trivial E M))) 0) := by
    let e : ((L.power j).homLine (LineCocycle.trivial E M)).Iso (L.power (-(j : ℤ))) :=
      ((L.power j).power (-1)).tensorTrivial.trans (by
        rw [power_power,mul_neg_one]
        exact LineCocycle.Iso.refl _)
    have hs' := h j hj hjr
    exact (moduleCohomologyEquiv 0 (divisorModuleIsoOfLine s e)).injective.subsingleton
  obtain ⟨f,hf⟩ := exists_injective_divisorRestriction s (LineCocycle.trivial E M) r 0 hs hr hv
  have hp : 0 < finrank ℂ (moduleCohomology (divisorStructureModule s) 0) := h₀.symm ▸ Nat.zero_lt_one
  let := FiniteDimensional.of_finrank_pos hp
  let := FiniteDimensional.of_injective f hf
  obtain ⟨x,hx⟩ := hx
  have hn : (L.powSection s r).val x = 0 := by rw [powSection_apply,hx,zero_pow hr.ne']
  have : Nontrivial (moduleCohomology (divisorStructureModule (L.powSection s r)) 0) :=
    ⟨_,_,divisorOne_ne_zero _ hn⟩
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective hf).trans h₀.le)
    (finrank_pos_iff.mpr inferInstance)

end LineCocycle

end ComplexGeometry
