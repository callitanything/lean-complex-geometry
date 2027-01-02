module

import ComplexGeometry.Surface.Resolution.ResolvePoint
public import ComplexGeometry.Surface.Resolution.MaximalMultiplicity
public import ComplexGeometry.Surface.Resolution.ResolutionOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Removing the finite set of singular points of maximal multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open PointBlowup
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
  (e : E ≃L[ℂ] ℂ × ℂ)

namespace HasSmoothStrictTransformOn

theorem remove_maximum {m : ℕ} (hr : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
      [T2Space Y] {κ : Type u} {A : LineCocycle E Y κ} {t : A.sections} {D : Set Y},
      IsCompact D → (∀ y ∈ D, ¬ HasSmoothSupportAt t y → A.multiplicityAt t y ≤ m) →
      HasSmoothStrictTransformOn e t D)
    (hK : IsCompact K)
    (hb : ∀ y ∈ K, ¬ HasSmoothSupportAt s y → L.multiplicityAt s y ≤ ↑(m+1 : ℕ))
    {r : ℕ} (T : Finset X) (hT : T.card ≤ r)
    (hc : ∀ x ∈ K ∩ singularLocusGE s (m+1), x ∈ T) :
    HasSmoothStrictTransformOn e s K := by
  classical
  induction r using Nat.strong_induction_on generalizing X ι with
  | ind r ih =>
    by_cases he : (K ∩ singularLocusGE s (m+1)).Nonempty
    · obtain ⟨a,ha⟩ := he
      have hm := (hb a ha.1 ha.2.1).antisymm ha.2.2
      obtain ⟨k,hk⟩ := exists_contactOrderAt e ha.2.1 hm
      have ht := (Finset.card_erase_lt_of_mem (hc a ha)).trans_le hT
      refine follow_point e (r := (T.erase a).card) ?_ hK hb (T.erase a) le_rfl a ha hk ?_
      · intro Y _ _ _ _ κ A t D hD ht' U hu hu'
        exact ih _ ht hD ht' U hu hu'
      · exact fun x hx hn ↦ Finset.mem_erase.mpr ⟨hn,hc x hx⟩
    · apply hr hK
      intro y hy hn
      by_contra! h
      exact he ⟨y,hy,hn,by simpa only [Nat.cast_succ] using Order.add_one_le_of_lt h⟩

/-- The inductive bound only concerns nonsmooth points of the support. -/
theorem of_multiplicity_bound {n : ℕ} (hK : IsCompact K)
    (hb : ∀ y ∈ K, ¬ HasSmoothSupportAt s y → L.multiplicityAt s y ≤ n) :
    HasSmoothStrictTransformOn e s K := by
  induction n generalizing X ι with
  | zero =>
    refine .smooth fun x hx ↦ of_not_not fun hn ↦ (pos_of_not_hasSmoothSupportAt hn).not_ge ?_
    simpa using hb x hx hn
  | succ m ih =>
    have hfin := finite_inter_singularLocusGE e hK hb
    refine remove_maximum e ?_ hK hb hfin.toFinset le_rfl ?_
    · intro Y _ _ _ _ κ A t D hD ht
      exact ih hD ht
    · exact fun _ hy ↦ hfin.mem_toFinset.mpr hy

end HasSmoothStrictTransformOn

/-- Resolve an effective divisor on a neighborhood of a compact set.
The condition on the section is local to that set. -/
theorem hasSmoothStrictTransformOn (hK : IsCompact K)
    (hd : ∀ x ∈ K, L.multiplicityAt s x ≠ ⊤) :
    HasSmoothStrictTransformOn e s K := by
  obtain ⟨n,hn⟩ := exists_multiplicity_bound_on e hK hd
  exact .of_multiplicity_bound e hK (fun y hy _ ↦ hn y hy)

end LineCocycle

end ComplexGeometry
