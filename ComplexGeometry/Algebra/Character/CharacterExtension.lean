module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Characters of a group extension
-/

public section

open Function

namespace ComplexGeometry

variable {G H A : Type*} [Group G] [Group H] [Group A]

theorem characterPullback_range_exact (i : H →* G) (p : G →* A) (hp : Surjective p)
    (he : p.ker = i.range) :
    LinearMap.range (characterPullback p) = LinearMap.ker (characterPullback i) := by
  ext χ
  constructor
  · rintro ⟨ψ, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext h
    have hh : p (i h) = 1 := by
      have hm : i h ∈ p.ker := by rw [he]; exact ⟨h, rfl⟩
      exact hm
    simp [characterPullback, hh]
  · intro hχ
    have hker : p.ker ≤ (AddMonoidHom.toMultiplicative χ).ker := by
      intro g hg
      rw [he] at hg
      obtain ⟨h, rfl⟩ := hg
      have heq := congrArg (fun f : RealCharacters H ↦ f (Additive.ofMul h))
        (LinearMap.mem_ker.mp hχ)
      change χ (Additive.ofMul (i h)) = 0
      simpa [characterPullback] using heq
    let ψ := p.liftOfSurjective hp ⟨AddMonoidHom.toMultiplicative χ, hker⟩
    refine ⟨MonoidHom.toAdditive ψ, ?_⟩
    ext x
    have heq := (p.liftOfSurjective hp).symm_apply_apply
      ⟨AddMonoidHom.toMultiplicative χ, hker⟩
    exact congrArg (fun g : {g : G →* Multiplicative ℝ // p.ker ≤ g.ker} ↦ g.val x) heq

theorem mem_range_characterPullback_iff (i : H →* G) (χ : RealCharacters H) :
    χ ∈ LinearMap.range (characterPullback i) ↔
      ∀ h : H, i h ∈ commutator G → χ (Additive.ofMul h) = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ h hh
    have hk := Group.Abelianization.commutator_le_ker (AddMonoidHom.toMultiplicative ψ) hh
    exact hk
  · intro hχ
    let f : H →* Group.Abelianization G := Group.Abelianization.of.comp i
    have hker : f.ker ≤ (AddMonoidHom.toMultiplicative χ).ker := by
      intro h hh
      apply hχ h
      change Group.Abelianization.of (i h) = 1 at hh
      exact (Group.Abelianization.ker_of G) ▸ hh
    have hker' : f.rangeRestrict.ker ≤ (AddMonoidHom.toMultiplicative χ).ker := by
      intro h hh
      apply hker
      exact congrArg Subtype.val hh
    let ψ : f.range →* Multiplicative ℝ :=
      f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
        ⟨AddMonoidHom.toMultiplicative χ, hker'⟩
    have hψ : ∀ h, ψ (f.rangeRestrict h) = χ (Additive.ofMul h) := by
      intro h
      have heq := (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective).symm_apply_apply
        ⟨AddMonoidHom.toMultiplicative χ, hker'⟩
      exact congrArg (fun g : {g : H →* Multiplicative ℝ // f.rangeRestrict.ker ≤ g.ker} ↦ g.val h) heq
    obtain ⟨φ, hφ⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property_addMonoidHom
      (MonoidHom.toAdditive f.range.subtype) Subtype.val_injective (MonoidHom.toAdditive ψ)
    refine ⟨φ.comp (MonoidHom.toAdditive Group.Abelianization.of), ?_⟩
    ext h
    have heq := congrArg (fun z : Additive f.range →+ ℝ ↦ z (Additive.ofMul (f.rangeRestrict h))) hφ
    exact heq.trans (hψ h)

end ComplexGeometry
