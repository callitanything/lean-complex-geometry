module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
import ComplexGeometry.Algebra.Character.ExtendedRank
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Betti numbers from integral singular homology

We use the integral rank with all infinite cardinals sent to infinity.
In degree one this can be computed from real characters of the fundamental
group, including when the fundamental group has torsion.
-/

@[expose] public noncomputable section

open Function Module TensorProduct

namespace ComplexGeometry

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The rank of integral singular homology in degree `n`. -/
def bettiNumber (n : ℕ) : ℕ∞ := Cardinal.toENat (Module.rank ℤ (IntegralHomology X n))

/-- The first Betti number is the rank of integral singular homology in degree one. -/
abbrev firstBettiNumber : ℕ∞ := bettiNumber X 1

theorem bettiNumber_eq_rank_rat_tensor (n : ℕ) :
    bettiNumber X n = Cardinal.toENat (Module.rank ℚ (ℚ ⊗[ℤ] IntegralHomology X n)) := by
  exact congrArg Cardinal.toENat
    (TensorProduct.isBaseChange ℤ (IntegralHomology X n) ℚ).rank_eq.symm

theorem bettiNumber_toNat (n : ℕ) :
    (bettiNumber X n).toNat = finrank ℤ (IntegralHomology X n) :=
  Cardinal.toNat_toENat _

theorem bettiNumber_eq_of_equiv {A : Type*} [AddCommGroup A] [Module ℤ A] {n : ℕ}
    (e : IntegralHomology X n ≃+ A) :
    bettiNumber X n = Cardinal.toENat (Module.rank ℤ A) := by
  let i : IntegralHomology X n ≃ₗ[ℤ] A := e.toIntLinearEquiv
  unfold bettiNumber
  simpa only [Cardinal.toENat_lift] using congrArg Cardinal.toENat i.lift_rank_eq

theorem bettiNumber_eq_of_equiv_finite {A : Type*} [AddCommGroup A] [Module ℤ A] [Module.Finite ℤ A]
    {n : ℕ} (e : IntegralHomology X n ≃+ A) :
    bettiNumber X n = finrank ℤ A := by
  rw [bettiNumber_eq_of_equiv X e, ← finrank_eq_rank, map_natCast]

/-- Homeomorphic spaces in the same universe have the same first Betti number. -/
theorem firstBettiNumber_eq_of_homeomorph {Y : Type u} [TopologicalSpace Y] (h : Nonempty (X ≃ₜ Y)) :
    firstBettiNumber X = firstBettiNumber Y := by
  obtain ⟨e⟩ := h
  exact bettiNumber_eq_of_equiv X (A := FirstHomology Y) (n := 1)
    (FirstHomology.homeomorphEquiv e)

variable {X} [PathConnectedSpace X] (o : X)

/-- The first Betti number is the dimension of the space of real
characters of the fundamental group. -/
theorem firstBettiNumber_eq_rank_characters :
    firstBettiNumber X = Cardinal.toENat (Module.rank ℝ (RealCharacters (FundamentalGroup X o))) := by
  let e := LinearEquiv.ofBijective _ (characterPullback_bijective_of_isAbelianization
    (isAbelianization_hurewicz o))
  change Cardinal.toENat (Module.rank ℤ (FirstHomology X)) = _
  refine Eq.trans ?_ (congrArg Cardinal.toENat e.rank_eq)
  have h (A : Type u) [AddCommGroup A] [m : Module ℤ A] :
      Cardinal.toENat (Module.rank ℤ A) = Cardinal.toENat (Module.rank ℝ (A →+ ℝ)) := by
    cases Subsingleton.elim (AddCommGroup.toIntModule A) m
    exact (toENat_rank_real_characters_eq_int A).symm
  exact h (FirstHomology X)

theorem firstBettiNumber_eq_of_finite_kernel {G : Type*} [Group G]
    (f : FundamentalGroup X o →* G) (hs : Surjective f) (hf : Finite f.ker) :
    firstBettiNumber X = Cardinal.toENat (Module.rank ℝ (RealCharacters G)) := by
  let e := LinearEquiv.ofBijective _ (characterPullback_bijective_of_finite_kernel f hs hf)
  rw [firstBettiNumber_eq_rank_characters o]
  simpa only [Cardinal.toENat_lift] using congrArg Cardinal.toENat e.symm.lift_rank_eq

theorem firstBettiNumber_eq_of_fundamentalGroup {G : Type*} [Group G]
    (e : FundamentalGroup X o ≃* G) :
    firstBettiNumber X = Cardinal.toENat (Module.rank ℝ (RealCharacters G)) := by
  apply firstBettiNumber_eq_of_finite_kernel o e.toMonoidHom e.surjective
  rw [MonoidHom.ker_eq_bot _ e.injective]
  infer_instance

theorem firstBettiNumber_eq_one_of_finite_kernel_int (f : FundamentalGroup X o →* Multiplicative ℤ)
    (hs : Surjective f) (hf : Finite f.ker) : firstBettiNumber X = 1 := by
  rw [firstBettiNumber_eq_of_finite_kernel o f hs hf]
  change Cardinal.toENat (Module.rank ℝ (ℤ →+ ℝ)) = 1
  rw [toENat_rank_real_characters_eq_int, rank_self, map_one]

variable {Y : Type*} [TopologicalSpace Y]

/-- A finite cover can only increase the first Betti number. -/
theorem firstBettiNumber_le_of_covering {p : X → Y} (hp : IsCoveringMap p)
    (hs : Surjective p) (hf : Finite {x : X // p x = p o}) :
    firstBettiNumber Y ≤ firstBettiNumber X := by
  have := hs.pathConnectedSpace hp.continuous
  let f := FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (x := o) rfl
  have hi : f.range.FiniteIndex := by
    have : Nonempty {x : X // p x = p o} := ⟨⟨o, rfl⟩⟩
    exact Subgroup.finiteIndex_iff.mpr ((index_fundamentalGroup_map hp
      (x := o) rfl).trans_ne Nat.card_pos.ne')
  rw [firstBettiNumber_eq_rank_characters (p o), firstBettiNumber_eq_rank_characters o]
  have h := Cardinal.toENat.monotone
    ((characterPullback f).lift_rank_le_of_injective (characterPullback_injective_of_finiteIndex f hi))
  change Cardinal.toENat _ ≤ Cardinal.toENat _ at h
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h
  exact h

end ComplexGeometry
