module

public import ComplexGeometry.Surface.Kodaira.Group.Character
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Algebra.Lattice.Complex.Overlattice
import ComplexGeometry.Surface.Kodaira.Group.Fiber
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck

/-!
# The translation case of a primary Kodaira cover

Both period groups of the quotient contain the original lattices, and
multiplication by a common positive integer takes them into the original
lattices. The vertical subgroup acts by pure translations.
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

namespace IsPrimaryKodairaCover

variable [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B]
  (h : IsPrimaryKodairaCover E π)

include h

theorem translatesBase_of_trivial (hc : h.baseCharacter t = 1) :
    TranslatesBase (π ∘ t.proj) := by
  have hf (g : deck (π ∘ t.proj)) (x : ℂ × ℂ) :
      (g • x).1 = x.1 + (g • (0 : ℂ × ℂ)).1 := by
    rw [h.fst_smul t g, hc, MonoidHom.one_apply, Units.val_one, one_mul]
  refine ⟨hf, fun g hg x ↦ ?_⟩
  let u := fun z : ℂ ↦ (g • (z, (0 : ℂ))).2
  have he (n : ℕ) (y : ℂ × ℂ) : (g ^ n • y).2 = y.2 + n • u y.1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, h.snd_smul t g, ih, horizontal_pow (hf g), hg, smul_zero,
        add_zero, succ_nsmul, add_assoc]
  obtain ⟨n, hn, hp⟩ := h.exists_power t
  obtain ⟨k, hk⟩ := hp g
  have hk' : k ∈ t.displacement.ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.ext
    apply Subtype.ext
    change (k • (0 : ℂ × ℂ)).1 = 0
    rw [← deckPostcomp_smul t.proj π k, hk, horizontal_pow (hf g), hg]
    simp
  rw [t.ker_displacement] at hk'
  obtain ⟨v, rfl⟩ := hk'
  have hm (z : ℂ) : n • u z = v.toAdd.val := by
    have hh := he n (z, 0)
    rw [← hk, deckPostcomp_smul, t.vertical_smul] at hh
    simpa using hh.symm
  have hu : u x.1 = u 0 := nsmul_right_injective hn.ne' ((hm x.1).trans (hm 0).symm)
  apply Prod.ext
  · rw [hf, hg, add_zero, Prod.fst_add, zero_add]
  · rw [h.snd_smul t g, Prod.snd_add, add_comm]
    exact congrArg (· + x.2) hu

omit h [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B]
    [TopologicalSpace Y] [ChartedSpace E Y] in
theorem le_horizontalPeriods (π : X → Y) : B ≤ horizontalPeriods (π ∘ t.proj) := by
  intro v hv
  obtain ⟨k, hk⟩ := t.displacement_surjective (Multiplicative.ofAdd (⟨v, hv⟩ : B))
  apply horizontalPeriods_of_deck_shift (g := deckPostcomp t.proj π k)
  intro x
  rw [deckPostcomp_smul, t.fst_smul, hk, add_comm]
  rfl

omit h [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B] [IsZLattice ℝ F]
    [TopologicalSpace Y] [ChartedSpace E Y] in
theorem le_fiberPeriods (π : X → Y) : F ≤ fiberPeriods (π ∘ t.proj) := by
  intro v hv
  rw [mem_fiberPeriods_iff]
  intro z w
  apply congrArg π
  rw [t.vertical_eq_iff, add_sub_cancel_left]
  exact hv

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem horizontalPeriods_lattice (ht : TranslatesBase (π ∘ t.proj)) :
    ∃ _ : DiscreteTopology (horizontalPeriods (π ∘ t.proj)),
      IsZLattice ℝ (horizontalPeriods (π ∘ t.proj)) := by
  obtain ⟨n, hn, hp⟩ := h.exists_power t
  apply isZLattice_of_bounded_denominators B _ (le_horizontalPeriods t π) hn
  intro v hv
  obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods hv
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient (h.quotient t) 0 (v, w) hw.symm
  obtain ⟨k, hk⟩ := hp g
  have he : (t.displacement k).toAdd.val = n • v := by
    change (k • (0 : ℂ × ℂ)).1 = _
    rw [← deckPostcomp_smul t.proj π k, hk, horizontal_pow (ht.horizontal g), hg,
      Prod.fst_zero, zero_add]
  rw [← he]
  exact (t.displacement k).toAdd.property

omit [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B] in
theorem fiberPeriods_lattice (ht : TranslatesBase (π ∘ t.proj)) :
    ∃ _ : DiscreteTopology (fiberPeriods (π ∘ t.proj)),
      IsZLattice ℝ (fiberPeriods (π ∘ t.proj)) := by
  obtain ⟨n, hn, hp⟩ := h.exists_power t
  apply isZLattice_of_bounded_denominators F _ (le_fiberPeriods t π) hn
  intro v hv
  have hw : (π ∘ t.proj) (0, v) = (π ∘ t.proj) 0 := by
    have ha := (mem_fiberPeriods_iff.mp hv) 0 0
    rw [zero_add] at ha
    exact ha
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient (h.quotient t) 0 (0, v) hw.symm
  obtain ⟨k, hk⟩ := hp g
  have he : k • (0 : ℂ × ℂ) = (0, n • v) := by
    rw [← deckPostcomp_smul t.proj π k, hk, vertical_pow
      (ht.vertical g (congrArg Prod.fst hg)), hg, add_zero]
  have ht' := deck.proj_smul k (0 : ℂ × ℂ)
  rw [he] at ht'
  simpa using (t.vertical_eq_iff 0 _ 0).mp ht'

end IsPrimaryKodairaCover

end ComplexGeometry
