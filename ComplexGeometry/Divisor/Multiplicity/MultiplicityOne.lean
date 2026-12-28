module

public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.Manifold.Germ.RegularGerm
public import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# Multiplicity one and a transverse differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ) {x : X}

include e in
theorem exists_arc_of_regular_germ {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hz : f x = 0) (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧
      ∀ᶠ z in 𝓝 0, f (c z) = z := by
  obtain ⟨U,hx,hfU,hdf⟩ := exists_regular_restriction hf hd
  obtain ⟨V,σ,hv,hs,hc,he⟩ := exists_local_section_of_surjective_mfderiv e hfU hdf
  change f x ∈ V at hv
  change σ (f x) = ⟨x,hx⟩ at hs
  rw [hz] at hv hs
  refine ⟨Subtype.val ∘ σ,by rw [comp_apply,hs],?_,?_⟩
  · exact (ContMDiffAt.subtypeVal_comp_iff U σ 0).mpr ((hc _ hv).contMDiffAt (V.isOpen.mem_nhds hv))
  · exact (show ∀ᶠ z in 𝓝 0, z ∈ V from V.isOpen.mem_nhds hv).mono he

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

include e in
theorem exists_orderAlong_one (hz : s.val x = 0) (hd : Surjective (sectionDifferential s x)) :
    ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧ L.orderAlong s c = 1 := by
  obtain ⟨c,h0,hc,he⟩ := exists_arc_of_regular_germ e
    (L.mem_sections_iff_at_index.mp s.property x) (by simpa using hz) hd
  refine ⟨c,h0,hc,?_⟩
  rw [orderAlong,h0]
  exact (curveOrderAt_congr (g := id) he).trans isSingleParameter_id.2

include e in
theorem multiplicityAt_eq_one_iff (hz : s.val x = 0) :
    L.multiplicityAt s x = 1 ↔ Surjective (sectionDifferential s x) := by
  constructor
  · intro h
    obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt s x
    subst x
    have hf := L.mem_sections_iff_at_index.mp s.property (c 0)
    have hs := (curveOrderAt_eq_one_iff_surjective (hf.comp 0 hc)
      (by rw [comp_apply,L.coeff_indexAt,hz])).mp (ho.trans h)
    rw [mfderiv_comp 0 (hf.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))] at hs
    intro z
    obtain ⟨v,hv⟩ := hs z
    exact ⟨mfderiv 𝓘(ℂ) 𝓘(ℂ,E) c 0 v,hv⟩
  · intro hd
    obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_one e hz hd
    rw [← h0] at hz ⊢
    exact le_antisymm ((multiplicityAt_le_orderAlong s hc).trans_eq ho)
      (Order.one_le_iff_ne_zero.mpr ((multiplicityAt_pos s _).mpr hz).ne')

end LineCocycle

end ComplexGeometry
