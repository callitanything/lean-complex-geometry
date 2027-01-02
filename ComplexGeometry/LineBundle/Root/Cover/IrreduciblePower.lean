module

import ComplexGeometry.LineBundle.Section.Power.PowerSectionStep
import ComplexGeometry.Divisor.Factorization.ComponentProduct
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection

/-!
# Powers of a reduced section along a single irreducible hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  {Z : Set M} (hZ : IsAnalyticHypersurface E Z) (hi : IsIrreducibleAnalyticSubset E Z)
  {L : LineCocycle E M M} {v : L.sections} (hv : L.IsReducedSection v Z)
  {K : LineCocycle E M κ} {u : K.sections}

include hZ hi hv

theorem exists_powerIso_of_irreducible_subset (hu : u ≠ 0)
    (hsub : ∀ x, u.val x = 0 → x ∈ Z) :
    ∃ (n : ℕ) (e : (L.power n).Iso K), e.hom.mapSections (L.powSection v n) = u := by
  classical
  have hsingle (j : analyticComponents E Z) : j.val = Z := by
    exact Subset.antisymm j.property.1.2 (j.property.2 ⟨hi, Subset.rfl⟩ j.property.1.2)
  let : Subsingleton (analyticComponents E Z) := ⟨fun j k ↦ Subtype.ext ((hsingle j).trans (hsingle k).symm)⟩
  let : Fintype (analyticComponents E Z) := Fintype.ofFinite _
  choose c hx hc using fun j : analyticComponents E Z ↦ hZ.exists_transverseArc_component j.property
  have hv' (j : analyticComponents E Z) : L.IsReducedSection v j.val := by
    rw [hsingle j]
    exact hv
  refine induction_on_components hZ hsub c hc hx (fun _ ↦ L) (fun _ ↦ v) hv'
    (fun K u ↦ ∃ (n : ℕ) (e : (L.power n).Iso K),
      e.hom.mapSections (L.powSection v n) = u) ?_ ?_ hu
  · intro κ K u hu
    obtain ⟨e, he⟩ := exists_powerIso_zero v u hu
    exact ⟨0, e, he⟩
  · intro κ K u j a hu ha ih
    obtain ⟨n, e, he⟩ := ih
    obtain ⟨f, hf⟩ := exists_powerIso_succ v a n e he
    exact ⟨n + 1, f, hf.trans ha⟩

theorem exists_powerIso_of_irreducible (hu : u ≠ 0)
    (heq : ∀ x, u.val x = 0 ↔ x ∈ Z) :
    ∃ (n : ℕ) (_ : 0 < n) (e : (L.power n).Iso K),
      e.hom.mapSections (L.powSection v n) = u := by
  obtain ⟨n, e, he⟩ := exists_powerIso_of_irreducible_subset hZ hi hv hu
    (fun x hx ↦ (heq x).mp hx)
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hi.nonempty
    have hu0 : u.val x = 0 := (heq x).mpr hx
    have hh := congrArg (fun w : K.sections ↦ w.val x) he
    simp only [Hom.mapSections_apply, powSection_apply, pow_zero, mul_one] at hh
    exact e.ne_zero x (hh.trans hu0)
  exact ⟨n, hn, e, he⟩

end LineCocycle

end ComplexGeometry
