module

public import ComplexGeometry.Surface.Inoue.TypeM.Quotient
import ComplexGeometry.Surface.Inoue.Upper.Betti
import ComplexGeometry.Surface.Bielliptic.Group.DiagonalLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The first Betti number in the translation family
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.InoueMData

variable (d : InoueMData)

private theorem norm_ne : ‖d.b‖ ≠ 1 := by
  intro h
  have he := d.volume
  rw [h, one_pow, mul_one] at he
  exact d.expands.ne' he

theorem action_free (n : ℕ) (hn : 0 < n) (x : d.L) (hx : d.action^[n] x = x) : x = 0 :=
  eq_zero_of_periodic_diagonal d.L d.action d.expands d.norm_ne (fun _ ↦ rfl) n hn x hx

theorem rank_one (K : Subgroup d.extension.group) (hK : K.FiniteIndex) :
    Cardinal.toENat (Module.rank ℝ (RealCharacters K)) = 1 := by
  have : Module.Finite ℤ d.L := ZLattice.module_finite ℝ d.L
  apply d.extension.rank_one d.levelEquiv.symm.toMonoidHom d.levelEquiv.symm.surjective _
    d.action d.action_free _ K
  · intro g hg
    have h : g = 1 := d.levelEquiv.symm.injective
      ((MonoidHom.mem_ker.mp hg).trans (map_one _).symm)
    exact ⟨1, by decide, by simp [h]⟩
  intro g
  obtain ⟨l, rfl⟩ := d.levelEquiv.surjective g
  refine ⟨d.levelEquiv (.ofAdd (d.action l.toAdd)), ?_, d.conjugation l.toAdd⟩
  simp

theorem firstBettiNumber_eq_one : firstBettiNumber d.Surface = 1 :=
  d.extension.firstBettiNumber_eq_one d.quotient d.rank_one

theorem firstBettiNumber_cover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {π : X → d.Surface} (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) :
    firstBettiNumber X = 1 :=
  d.extension.firstBettiNumber_cover d.quotient d.rank_one hc hf

theorem isClassVII : IsClassVII (ℂ × ℂ) d.Surface :=
  ⟨d.surface, d.cover.kodairaDimension_eq_bot d.surface.dimension, d.firstBettiNumber_eq_one⟩

end ComplexGeometry.InoueMData
