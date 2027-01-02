module

import ComplexGeometry.LineBundle.Root.Cover.IrreduciblePower
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection

/-!
# Sections supported on an irreducible divisor in arbitrary presentations
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {Z : Set M}
  {L : LineCocycle E M ι} {v : L.sections}

theorem IsReducedSection.centered (hv : L.IsReducedSection v Z) :
    L.centered.IsReducedSection ⟨v.val, by rw [L.centered_sections]; exact v.property⟩ Z := by
  intro i x hx
  exact hv (L.indexAt i) x hx

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]

theorem IsReducedSection.exists_powerIso (hv : L.IsReducedSection v Z)
    (hZ : IsAnalyticHypersurface E Z) (hi : IsIrreducibleAnalyticSubset E Z)
    {K : LineCocycle E M κ} {u : K.sections} (hu : u ≠ 0)
    (hsub : ∀ x, u.val x = 0 → x ∈ Z) :
    ∃ (n : ℕ) (e : (L.power n).Iso K), e.hom.mapSections (L.powSection v n) = u := by
  obtain ⟨n, e, he⟩ := exists_powerIso_of_irreducible_subset hZ hi hv.centered hu hsub
  refine ⟨n, (L.centeredIso.symm.power n).trans e, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrArg (fun s : K.sections ↦ s.val x) he
  change (e.hom.val x * (L.centeredIso.symm.hom.val x ^ (n : ℤ))) *
    v.val x ^ n = u.val x
  simpa [centeredIso_apply, Iso.symm, zpow_natCast, Hom.mapSections_apply,
    powSection_apply] using hh

end LineCocycle

end ComplexGeometry
