module

import ComplexGeometry.Algebra.GroupExtension.Central.CentralRank
import ComplexGeometry.Surface.EllipticBundle.Group
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Character
public import Mathlib.GroupTheory.Nilpotent
import ComplexGeometry.Algebra.GroupExtension.Central.ExtensionRank
import ComplexGeometry.Algebra.Lattice.Complex.LatticeFunctionals
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# First Betti number of an elliptic bundle over an elliptic curve

Nontrivial linear monodromy removes both vertical real characters.
If the action is trivial, the two possible Betti numbers are three
and four, according as the derived group is nontrivial or trivial.
-/

public section

open Module Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} [IsZLattice ℝ F]

namespace EllipticCoordinates

variable (t : EllipticCoordinates E B F f)

private theorem characterPullback_vertical_eq_bot (hc : t.linearCharacter ≠ 1) :
    LinearMap.range (characterPullback t.vertical) = ⊥ := by
  obtain ⟨g, hg⟩ : ∃ g, t.linearCharacter g ≠ 1 := by
    by_contra! h
    exact hc (MonoidHom.ext h)
  let c : ℂ := t.linearCharacter g
  have hne : c - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hg (Units.ext h))
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro φ
  obtain ⟨u, hu⟩ := (latticeRestriction_bijective F).surjective
    (show F →+ ℝ from characterPullback t.vertical φ)
  let A := LinearMap.mulLeft ℝ c
  have ha : u.comp A = u := by
    apply (latticeRestriction_bijective F).injective
    apply AddMonoidHom.ext
    intro v
    obtain ⟨w, he, hw⟩ := t.conjugate_vertical g (Multiplicative.ofAdd v)
    change u (c * v.val) = u v.val
    rw [show c * v.val = w.toAdd.val from hw.symm]
    change latticeRestriction F u w.toAdd = latticeRestriction F u v
    rw [hu]
    have he' := congrArg (fun k : deck t.proj ↦ φ (Additive.ofMul k)) he
    simp only [ofMul_mul, map_add] at he'
    rw [add_comm _ (φ (Additive.ofMul g))] at he'
    exact (add_left_cancel he').symm
  have hz : u = 0 := by
    apply LinearMap.ext
    intro z
    let x := z / (c - 1)
    have hx : c * x - x = z := by
      simpa only [sub_mul, one_mul] using mul_div_cancel₀ z hne
    change u z = 0
    rw [← hx, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun ha x)
  rw [hz, map_zero] at hu
  exact hu.symm

variable [IsZLattice ℝ B] [T2Space Y]

theorem firstBettiNumber_eq :
    firstBettiNumber Y = (finrank ℝ (RealCharacters (deck t.proj)) : ℕ∞) := by
  have := finiteDimensional_realCharacters_lattice_extension t.vertical t.displacement
    t.displacement_surjective t.ker_displacement
  have : PathConnectedSpace Y := t.surjective.pathConnectedSpace t.quotient.continuous
  obtain ⟨e⟩ := t.fundamentalGroup (t.proj 0)
  rw [firstBettiNumber_eq_of_fundamentalGroup _ e, ← finrank_eq_rank, map_natCast]

theorem firstBettiNumber_of_nontrivial (hc : t.linearCharacter ≠ 1) :
    firstBettiNumber Y = 2 := by
  rw [t.firstBettiNumber_eq, finrank_realCharacters_lattice_extension t.vertical t.displacement
    t.displacement_surjective t.ker_displacement, t.characterPullback_vertical_eq_bot hc,
    finrank_bot]
  norm_num

omit [IsZLattice ℝ B] in
theorem central_of_trivial (hc : t.linearCharacter = 1) :
    t.displacement.ker ≤ Subgroup.center (deck t.proj) := by
  rw [t.ker_displacement]
  rintro _ ⟨v, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun g ↦ (t.commute_vertical_of_mem_ker g (by rw [hc]; rfl) v).eq

open scoped Classical in
theorem firstBettiNumber_of_trivial (hc : t.linearCharacter = 1) :
    firstBettiNumber Y = if commutator (deck t.proj) = ⊥ then 4 else 3 := by
  rw [t.firstBettiNumber_eq, finrank_realCharacters_of_central_lattice_extension t.vertical
    t.vertical_injective t.displacement t.displacement_surjective t.ker_displacement
    (t.central_of_trivial hc)]
  split <;> norm_num

theorem firstBettiNumber_eq_two_iff :
    firstBettiNumber Y = 2 ↔ t.linearCharacter ≠ 1 := by
  refine ⟨fun hb hc ↦ ?_, t.firstBettiNumber_of_nontrivial⟩
  rw [t.firstBettiNumber_of_trivial hc] at hb
  split at hb <;> norm_num at hb

theorem firstBettiNumber_eq_three_iff :
    firstBettiNumber Y = 3 ↔ t.linearCharacter = 1 ∧ commutator (deck t.proj) ≠ ⊥ := by
  constructor
  · intro hb
    have h : t.linearCharacter = 1 := by
      by_contra hc
      rw [t.firstBettiNumber_of_nontrivial hc] at hb
      norm_num at hb
    refine ⟨h, fun h' ↦ ?_⟩
    rw [t.firstBettiNumber_of_trivial h, ite_eq_left h'] at hb
    norm_num at hb
  · rintro ⟨h, h'⟩
    rw [t.firstBettiNumber_of_trivial h, ite_eq_right h']

omit [IsZLattice ℝ B] in
theorem nilpotent_of_trivial (hc : t.linearCharacter = 1) : Group.IsNilpotent (deck t.proj) := by
  have hh := t.nilpotent_ker_linearCharacter
  rw [hc, MonoidHom.ker_one] at hh
  exact Group.isNilpotent_top.mp hh

end EllipticCoordinates

variable [T2Space Y]

theorem HasEllipticBundle.firstBettiNumber_cases (h : HasEllipticBundle E Y) :
    firstBettiNumber Y = 2 ∨ firstBettiNumber Y = 3 ∨ firstBettiNumber Y = 4 := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  by_cases hc : t.linearCharacter = 1
  · right
    rw [t.firstBettiNumber_of_trivial hc]
    split <;> simp
  · exact Or.inl (t.firstBettiNumber_of_nontrivial hc)

omit [T2Space Y] in
theorem IsPrimaryKodairaSurface.nilpotent_noncommutative (h : IsPrimaryKodairaSurface E Y)
    (y : Y) : Group.IsNilpotent (FundamentalGroup Y y) ∧
      ¬IsMulCommutative (FundamentalGroup Y y) := by
  obtain ⟨hY, hb, B, F, _, _, _, _, f, hf⟩ := h
  have := hY.hausdorff
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  obtain ⟨hc, hd⟩ := t.firstBettiNumber_eq_three_iff.mp hb
  have := t.nilpotent_of_trivial hc
  refine ⟨Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective, fun h ↦ ?_⟩
  apply hd
  apply (commutator_eq_bot_iff _).mpr
  refine ⟨⟨fun a b ↦ e.symm.injective ?_⟩⟩
  rw [map_mul, map_mul, mul_comm']

end ComplexGeometry
