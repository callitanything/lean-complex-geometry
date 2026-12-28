module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Evaluation with a fixed transcendental value

When an integral domain has transcendence degree at most one, fixing the image
of one element at a transcendental value leaves only finitely many possible
images for any second element. Neither finite generation nor a common bound
on the degrees of the equations is needed.
-/

public section

open Algebra Cardinal Function Polynomial Set

namespace ComplexGeometry

variable {K A B : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing B] [IsDomain B] [Algebra K B]

theorem finite_values_of_trdeg_le_one (h : trdeg K A ≤ 1) {s : A} {u : B}
    (hu : Transcendental K u) (t : A) :
    {v : B | ∃ φ : A →ₐ[K] B, φ s = u ∧ φ t = v}.Finite := by
  by_cases hex : ∃ φ : A →ₐ[K] B, φ s = u
  case neg =>
    refine Set.finite_empty.subset ?_
    rintro _ ⟨φ, hs, -⟩
    exact (hex ⟨φ, hs⟩).elim
  obtain ⟨φ, hs⟩ := hex
  have ht : Transcendental K s := fun ha ↦ hu (hs ▸ ha.algHom φ)
  have hi : AlgebraicIndependent K (fun _ : Unit ↦ s) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)
  let S := adjoin K (range fun _ : Unit ↦ s)
  have : Algebra.IsAlgebraic S A := hb.isAlgebraic
  let ρ := φ.toRingHom.comp (algebraMap S A)
  have repr (a : S) : ∃ p : K[X], aeval s p = a.val := by
    obtain ⟨a, hmem⟩ := a
    rw [show S = adjoin K {s} by unfold S; rw [Set.range_const],
      adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  have hinj : Injective ρ := by
    intro a b he
    obtain ⟨p, hp⟩ := repr a
    obtain ⟨q, hq⟩ := repr b
    change φ a.val = φ b.val at he
    rw [← hp, ← hq, ← aeval_algHom_apply, ← aeval_algHom_apply, hs] at he
    exact Subtype.ext (hp.symm.trans ((congrArg _ (transcendental_iff_injective.mp hu he)).trans hq))
  obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := S) t
  have hne : p.map ρ ≠ 0 := fun h0 ↦ hp (Polynomial.map_injective ρ hinj
    (h0.trans (Polynomial.map_zero ρ).symm))
  refine (p.map ρ).roots.finite_toSet.subset ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have heq : ρ = ψ.toRingHom.comp (algebraMap S A) := by
    ext a
    obtain ⟨q, hq⟩ := repr a
    change φ a.val = ψ a.val
    rw [← hq, ← aeval_algHom_apply, ← aeval_algHom_apply, hs, hψ]
  apply (mem_roots hne).mpr
  rw [IsRoot, eval_map, heq]
  change eval₂ _ (ψ.toRingHom t) p = 0
  rw [← hom_eval₂, ← aeval_def, he, map_zero]

end ComplexGeometry
