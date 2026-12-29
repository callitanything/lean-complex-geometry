module

public import ComplexGeometry.Fibration.Stein.GenusOneRegular
public import ComplexGeometry.Fibration.Stein.Factorization
public import ComplexGeometry.Curve.Map.Genus
public import ComplexGeometry.Surface.Fibration.Ramification.GeneralType

/-!
# The tangent test for possibly disconnected fibres
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs h in
/-- Apply the connected-fibre calculation to the first arrow of the
Stein factorization. The second arrow can have ramification, which
is detected by the genus of the intermediate curve. -/
theorem IsMinimalSurface.exists_generalType_stein_test (hg : 0 < curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (curveGenus B : ℤ) - 4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) ↔ curveGenus B = 1 ∧
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,hm.dimension])
  obtain ⟨C,t,c,hc,hT,hC,hn,q,r,hq,hr,he,hqs,hrs,_,_,hf,_⟩ :=
    exists_stein_factorization_curve hp hp.continuous.isProperMap hs e
  let := hqs.compactSpace hq.continuous
  have hle := curveGenus_le_of_surjective hr hrs
  obtain ⟨ι,L,V,hV,hfin,ht,hz⟩ :=
    hm.exists_generalType_fibration_test hq hqs h (lt_of_lt_of_le hg hle)
  refine ⟨ι,L,V,hV,hfin,le_trans (by omega) ht,?_⟩
  constructor
  · intro h₀
    have h₁ : curveGenus C = 1 := by have := h₀.1; omega
    have h₂ : curveGenus B = 1 := by omega
    refine ⟨h₂,?_⟩
    rw [← he]
    exact (surjective_mfderiv_comp_iff_genus_one hr hrs h₂ hq hqs).mpr
      ⟨h₁,(hz hf h₁).mp h₀⟩
  · rintro ⟨hb,hsu⟩
    rw [← he] at hsu
    obtain ⟨h₁,h₂⟩ := (surjective_mfderiv_comp_iff_genus_one hr hrs hb hq hqs).mp hsu
    exact (hz hf h₁).mpr h₂

end ComplexGeometry
