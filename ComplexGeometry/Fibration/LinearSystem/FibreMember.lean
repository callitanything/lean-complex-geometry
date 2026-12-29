module

public import ComplexGeometry.Fibration.LinearSystem.Dimension
public import ComplexGeometry.Fibration.LinearSystem.FibreGrowth

/-!
# A member containing a full fibre over a genus-one base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] [Nontrivial B] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (L : LineCocycle E X ι)
  (hv : finrank ℂ ((((line (point b)).pullback hp).homLine L).cohomology 1) = 0) (hg : curveGenus B = 1)

include hs e hr hv hg in
/-- One extra section forces a nonzero member containing a whole fibre.
The fibre so obtained may be singular or nonreduced. -/
theorem exists_divisible_by_fibre_of_extra
    {t : (((line (point b)).pullback hp).tensor L).sections} (ht : ∀ v : L.sections, ((line (point b)).pullback hp).tensorSections L (fibreDivisorSection hp b) v ≠ t) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fibreDivisorSection hp c) u := by
  by_contra! h
  have hn (c : B) (u : L.sections) (hu : DividesSection (fibreDivisorSection hp c) u) :
      u = 0 := Classical.byContradiction fun h' ↦ h c u h' hu
  let H := line (point b)
  let := L.finiteDimensional_sections
  let r := finrank ℂ L.sections
  let s := finBasis ℂ L.sections
  let n := r + 1
  have hl := finrank_twisted_lower_of_genus_one hp hs s.linearIndependent hn
    (isPointSection b).ne_zero ht hg (isPointSection b).degree_eq_one n (Nat.succ_pos r)
  have hu := finrank_twist_power_point_le hp hs b e hr L hv (n + 1)
  obtain ⟨g⟩ := (picardClass_eq_iff
    ((((H.power n).tensor H).pullback hp).tensor L)
    (((H.power (n + 1 : ℕ)).pullback hp).tensor L)).mp (by
      simp only [pullback_tensor,pullback_power,picardClass_tensor,picardClass_power,
        Nat.cast_add,Nat.cast_one,zpow_add,zpow_one])
  rw [Fintype.card_fin,g.sectionsEquivComplex.finrank_eq] at hl
  have hle : (n + 1) * r + n ≤ (n + 1 + 1) * r := hl.trans hu
  rw [add_mul (n + 1) 1,one_mul] at hle
  omega

end ComplexGeometry.LineCocycle
