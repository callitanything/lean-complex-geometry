module

public import ComplexGeometry.Surface.Resolution.ResolutionOn
public import ComplexGeometry.Surface.Resolution.MaximalMultiplicity
public import ComplexGeometry.Surface.Resolution.Multiplicity.SurfaceContact
import ComplexGeometry.Surface.Resolution.Equation.ContactDrop
import ComplexGeometry.Surface.Resolution.SingularSuccessor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Following one singular point until the multiplicity drops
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

/-- Keep at most `r` other points of maximal multiplicity. The active
point has at most one successor with that multiplicity. Induct on its
contact order, then use the result for the other points. -/
theorem follow_point {m r : ℕ}
    (hr : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
      [T2Space Y] {κ : Type u} {A : LineCocycle E Y κ} {t : A.sections} {D : Set Y},
      IsCompact D →
      (∀ y ∈ D, ¬ HasSmoothSupportAt t y → A.multiplicityAt t y ≤ ↑(m+1 : ℕ)) →
      ∀ U : Finset Y, U.card ≤ r → (∀ y ∈ D ∩ singularLocusGE t (m+1), y ∈ U) →
        HasSmoothStrictTransformOn e t D)
    {k : ℕ} (hK : IsCompact K)
    (hb : ∀ y ∈ K, ¬ HasSmoothSupportAt s y → L.multiplicityAt s y ≤ ↑(m+1 : ℕ))
    (T : Finset X) (hT : T.card ≤ r)
    (a : X) (ha : a ∈ K ∩ singularLocusGE s (m+1)) (hk : HasContactOrderAt s a m k)
    (hc : ∀ x ∈ K ∩ singularLocusGE s (m+1), x ≠ a → x ∈ T) :
    HasSmoothStrictTransformOn e s K := by
  classical
  induction k using Nat.strong_induction_on generalizing X ι with
  | ind k ih =>
    have hm := (hb a ha.1 ha.2.1).antisymm ha.2.2
    have hs : L.multiplicityAt s a ≠ ⊤ := by simp [hm]
    have h₂ : 2 ≤ (L.multiplicityAt s a).toNat := by
      rw [hm,ENat.toNat_natCast]
      have := hk.pos
      omega
    refine .step a ha.1 ha.2.1 hs h₂ ?_
    let D := blowdown e a ⁻¹' K
    let t := strictTransform e a s hs
    let U := T.image (lift e a)
    have hu : U.card ≤ r := Finset.card_image_le.trans hT
    have hd : IsCompact D := (isProperMap_blowdown e a).isCompact_preimage hK
    have hh := multiplicityAt_strictTransform_bound e a s hs hm.le hb
    by_cases he : ∃ p ∈ D ∩ singularLocusGE t (m+1), blowdown e a p = a
    · obtain ⟨p,hp,hp'⟩ := he
      obtain ⟨l,hl,hk'⟩ := exists_lt_contactOrderAt e a s hs hm hk hp' hp.2.2
      refine ih l hl hd hh U hu p hp hk' ?_
      intro q hq hn
      exact mem_image_of_singularLocusGE e a s hs hc hq
        (fun hq' ↦ hn (eq_of_singularLocusGE_exceptional e a s hs hm hp.2 hp' hq.2 hq'))
    · refine hr hd hh U hu ?_
      intro q hq
      exact mem_image_of_singularLocusGE e a s hs hc hq (fun hq' ↦ he ⟨q,hq,hq'⟩)

end HasSmoothStrictTransformOn

end LineCocycle

end ComplexGeometry
