module

public import ComplexGeometry.Surface.Kodaira.Tower
public import ComplexGeometry.Surface.EllipticBundle.Deck
import ComplexGeometry.Algebra.GroupExtension.Central.CentralPowers
import ComplexGeometry.Surface.EllipticBundle.Betti

/-!
# Vertical commutators in two finite-index subgroups

Two power lifts have a nonidentity central commutator. Their conjugates
in the primary group also have vertical commutator. When conjugation acts
trivially on the base displacements the two commutators agree.
-/

public section

open Function Filter Set Module
open scoped Manifold ContDiff Topology commutatorElement

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {π : X → Y}

namespace EllipticCoordinates

variable [T2Space X]

theorem exists_vertical_commutator (x y : deck t.proj) :
    ∃ v, t.vertical v = ⁅x, y⁆ := by
  have h : ⁅x, y⁆ ∈ t.displacement.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  rw [t.ker_displacement] at h
  exact h

theorem torsionFree_vertical (x : deck t.proj) (hx : x ∈ t.displacement.ker)
    (m : ℕ) (hm : 0 < m) (he : x ^ m = 1) : x = 1 := by
  rw [t.ker_displacement] at hx
  obtain ⟨v, rfl⟩ := hx
  have h : v ^ m = 1 := t.vertical_injective (by rw [map_pow, he, map_one])
  have h' : m • v.toAdd.val = 0 :=
    congrArg (fun w : F ↦ w.val) (show m • v.toAdd = 0 by rw [← toAdd_pow, h, toAdd_one])
  have hv : v.toAdd.val = 0 := nsmul_right_injective hm.ne' (h'.trans (smul_zero m).symm)
  rw [show v = 1 from Multiplicative.ext (Subtype.ext hv), map_one]

variable [IsZLattice ℝ B]

theorem exists_nontrivial_vertical_commutator (hb : firstBettiNumber X = 3)
    {n : ℕ} (hn : 0 < n) :
    ∃ x y : deck t.proj, ∃ v, t.vertical v = ⁅x ^ n, y ^ n⁆ ∧ v.toAdd.val ≠ 0 := by
  obtain ⟨ha, hd⟩ := t.firstBettiNumber_eq_three_iff.mp hb
  obtain ⟨x, y, he⟩ := exists_ne_one_commutator_pow t.displacement
    (t.central_of_trivial ha) hd t.torsionFree_vertical hn
  obtain ⟨v, hv⟩ := t.exists_vertical_commutator (x ^ n) (y ^ n)
  refine ⟨x, y, v, hv, ?_⟩
  intro h
  exact he (by rw [← hv, show v = 1 from Multiplicative.ext (Subtype.ext h), map_one])

end EllipticCoordinates

namespace IsPrimaryKodairaCover

omit [IsZLattice ℝ F] [TopologicalSpace Y] [ChartedSpace E Y] in
theorem conjugate_smul {g : deck (π ∘ t.proj)} {k l : deck t.proj}
    (he : deckPostcomp t.proj π l = g * deckPostcomp t.proj π k * g⁻¹) (x : ℂ × ℂ) :
    g • (k • x) = l • (g • x) := by
  rw [← deckPostcomp_smul t.proj π l, he, mul_smul, inv_smul_smul, mul_smul, deckPostcomp_smul]

variable [T2Space X] [T2Space Y] [IsZLattice ℝ B] (h : IsPrimaryKodairaCover E π)

include h in
theorem exists_vertical_pair (g : deck (π ∘ t.proj)) :
    ∃ v w : Multiplicative F, v.toAdd.val ≠ 0 ∧
      (∀ x : ℂ × ℂ, g • ((0, v.toAdd.val) + x) = (0, w.toAdd.val) + g • x) ∧
      ((∃ b : ℂ, ∀ x : ℂ × ℂ, (g • x).1 = x.1 + b) → w = v) := by
  obtain ⟨n, hn, hpow⟩ := h.exists_conjugate_power t
  obtain ⟨x, y, v, hv, hne⟩ := t.exists_nontrivial_vertical_commutator h.primary.2.1 hn
  obtain ⟨x', hx⟩ := hpow g x
  obtain ⟨y', hy⟩ := hpow g y
  obtain ⟨w, hw⟩ := t.exists_vertical_commutator x' y'
  have he : deckPostcomp t.proj π (t.vertical w) =
      g * deckPostcomp t.proj π (t.vertical v) * g⁻¹ := by
    rw [hw, hv, map_commutatorElement, map_commutatorElement, hx, hy]
    exact (map_commutatorElement (MulAut.conj g) _ _).symm
  refine ⟨v, w, hne, fun z ↦ conjugate_smul t he z, ?_⟩
  rintro ⟨b, hb⟩
  have hd (k l : deck t.proj) (hk : deckPostcomp t.proj π l =
      g * deckPostcomp t.proj π k * g⁻¹) : t.displacement l = t.displacement k := by
    have h₁ := congrArg Prod.fst (conjugate_smul t hk 0)
    rw [hb, t.fst_smul, t.fst_smul, hb] at h₁
    simp only [Prod.fst_zero, zero_add, add_zero] at h₁
    exact Multiplicative.ext (Subtype.ext (add_right_cancel h₁.symm))
  apply t.vertical_injective
  rw [hw, hv]
  exact commutatorElement_eq_of_proj_eq t.displacement
    (t.central_of_trivial (t.firstBettiNumber_eq_three_iff.mp h.primary.2.1).1)
    (hd _ _ hx) (hd _ _ hy)

end IsPrimaryKodairaCover

end ComplexGeometry
