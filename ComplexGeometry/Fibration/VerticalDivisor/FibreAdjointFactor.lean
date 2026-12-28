module

public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic

/-!
# A factor of a vertical section on the reduced fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ μ : Type*} (A : LineCocycle ℂ B ι) {L : LineCocycle E X κ}
  {K : LineCocycle E X μ} {n : ℕ}
  (f : (L.power n).Hom ((A.pullback hp).homLine K))
  (hf : ∀ x, p x = b → f.val x ≠ 0)

include hf

theorem fibre_factor_coeff (w : X → ℂ)
    {x y : X} (hx : p x = b) (hy : p y = b)
    (hl : y ∈ L.domain (L.indexAt x)) (hk : y ∈ K.domain (K.indexAt x)) :
    (L.power (↑(n+1 : ℕ))).coeff (fun z ↦ w z / f.val z) (L.indexAt x) y =
      (K.tensor L).coeff w ((K.tensor L).indexAt x) y /
        ((L.power n).homLine ((A.pullback hp).homLine K)).coeff f.val
          (((L.power n).homLine ((A.pullback hp).homLine K)).indexAt x) y := by
  have ha : (A.pullback hp).factor ((A.pullback hp).indexAt y)
      ((A.pullback hp).indexAt x) y = 1 := by
    change A.factor (A.indexAt (p y)) (A.indexAt (p x)) (p y) = 1
    rw [hy,hx,A.self _ _ (A.mem_domain b)]
  have hl' := L.factor_ne_zero (L.mem_domain y) hl
  have hk' := K.factor_ne_zero (K.mem_domain y) hk
  have hn := hf y hy
  change _ = _ / ((L.power n).homLine ((A.pullback hp).homLine K)).coeff f.val
    (L.indexAt x,((A.pullback hp).indexAt x,K.indexAt x)) y
  rw [homLine_coeff,homLine_coeff,ha,div_one]
  simp only [coeff,power,tensor,zpow_natCast,pow_succ]
  field_simp

theorem IsSectionAlong.div_fibre_factor {w : X → ℂ}
    (hw : (K.tensor L).IsSectionAlong (p ⁻¹' {b}) w) :
    (L.power (↑(n+1 : ℕ))).IsSectionAlong (p ⁻¹' {b}) (fun z ↦ w z / f.val z) := by
  intro x hx
  obtain ⟨g,hg,he⟩ := hw x hx
  let F := (L.power n).homLine ((A.pullback hp).homLine K)
  have hfn := mt (F.coeff_eq_zero_iff f.val (F.mem_domain x)).mp (hf x hx)
  refine ⟨_,hg.div₀ (F.mem_sections_iff_at_index.mp f.property x) hfn,?_⟩
  filter_upwards [he,(L.domain _).isOpen.mem_nhds (L.mem_domain x),
    (K.domain _).isOpen.mem_nhds (K.mem_domain x)] with y hy hl hk h
  exact (fibre_factor_coeff hp b A f hf w hx h hl hk).trans (congrArg (· / _) (hy h))

end LineCocycle

end ComplexGeometry
