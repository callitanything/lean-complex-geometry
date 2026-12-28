module

public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Local coefficients under a morphism from a nonnegative power
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {x : X} {i : ι} (v : L.sections) {n : ℕ} (f : (L.power n).Hom K)

theorem coeff_mapSections_powSection (hi : x ∈ L.domain i) (j : κ) :
    K.coeff (f.mapSections (L.powSection v n)).val j x =
      ((L.power n).homLine K).coeff f.val (i,j) x * L.coeff v.val i x ^ n := by
  rw [homLine_coeff,coeff,Hom.mapSections_apply,powSection_apply]
  change _ = (K.factor (K.indexAt x) j x * f.val x / L.factor (L.indexAt x) i x ^ (n : ℤ)) *
    (L.factor (L.indexAt x) i x * v.val x) ^ n
  rw [zpow_natCast,mul_pow]
  have hn := L.factor_ne_zero (L.mem_domain x) hi
  field_simp

theorem exists_unit_coeff_of_mapSections_powSection {j : κ} {u : K.sections}
    (hi : x ∈ L.domain i) (hj : x ∈ K.domain j) (hf : f.val x ≠ 0)
    (he : f.mapSections (L.powSection v n) = u) :
    ∃ h : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ h x ∧ h x ≠ 0 ∧
      K.coeff u.val j =ᶠ[𝓝 x] fun y ↦ h y * L.coeff v.val i y ^ n := by
  let M := (L.power n).homLine K
  have hx : x ∈ M.domain (i,j) := ⟨hi,hj⟩
  refine ⟨M.coeff f.val (i,j),
    (M.mem_sections_iff.mp f.property _ x hx).contMDiffAt ((M.domain _).isOpen.mem_nhds hx),
    mt (M.coeff_eq_zero_iff f.val hx).mp hf,?_⟩
  filter_upwards [(L.domain i).isOpen.mem_nhds hi] with y hy
  rw [← he,coeff_mapSections_powSection v f hy j]

end ComplexGeometry.LineCocycle
