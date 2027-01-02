module

public import ComplexGeometry.Surface.Kodaira.Group.Character
import ComplexGeometry.Algebra.GroupExtension.Central.CentralTransfer
import ComplexGeometry.Algebra.Lattice.Rotation.RotationInvariant
public import ComplexGeometry.Surface.EllipticBundle.Deck
import ComplexGeometry.Algebra.Character.CharacterExtension
import ComplexGeometry.Algebra.GroupExtension.Central.ExtensionRank
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Surface.Inoue.Upper.VerticalCommutator
import ComplexGeometry.Surface.Kodaira.Group.Fiber
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# First Betti number in the presence of a nonidentity base multiplier

The restriction of a real character to the vertical periods determines
it. Transfer from the primary group gives the full one-dimensional space
of possible vertical restrictions, without a normality condition.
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

theorem base_character_vanishes (hc : h.baseCharacter t ≠ 1)
    (φ : RealCharacters (deck (π ∘ t.proj))) (ψ : B →+ ℝ)
    (he : ∀ k : deck t.proj,
      φ (Additive.ofMul (deckPostcomp t.proj π k)) = ψ (t.displacement k).toAdd) :
    ψ = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, h.baseCharacter t g ≠ 1 := by
    by_contra! h
    exact hc (MonoidHom.ext h)
  have hne : (h.baseCharacter t g : ℂ) ≠ 1 := fun e ↦ hg (Units.ext e)
  obtain ⟨n, hn, hp⟩ := h.exists_conjugate_power t
  apply eq_zero_of_rotated_sublattice B hne hn ψ
  intro v
  obtain ⟨k, hk⟩ := t.displacement_surjective (Multiplicative.ofAdd v)
  obtain ⟨l, hl⟩ := hp g k
  refine ⟨(t.displacement l).toAdd, ?_, ?_⟩
  · have hv := congrArg Prod.fst (conjugate_smul t hl 0)
    rw [h.fst_smul t g, t.fst_smul, t.fst_smul l, map_pow, hk, toAdd_pow,
      toAdd_ofAdd, Prod.fst_zero, add_zero] at hv
    exact add_right_cancel hv.symm
  · have heq := congrArg (fun a ↦ φ (Additive.ofMul a)) hl
    simp only [ofMul_mul, ofMul_inv, map_add, map_neg, map_pow,
      ofMul_pow, map_nsmul, he, hk, toAdd_ofAdd] at heq
    rw [heq]
    abel

theorem vertical_restriction_injective (hc : h.baseCharacter t ≠ 1) :
    Injective (characterPullback ((deckPostcomp t.proj π).comp t.vertical)) := by
  let i := deckPostcomp t.proj π
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  intro φ hφ
  have hm : characterPullback i φ ∈ LinearMap.ker (characterPullback t.vertical) :=
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hφ)
  rw [← characterPullback_range_exact t.vertical t.displacement
    t.displacement_surjective t.ker_displacement] at hm
  obtain ⟨ψ, hψ⟩ := hm
  have hz : ψ = 0 := h.base_character_vanishes t hc φ ψ
    (fun k ↦ (DFunLike.congr_fun hψ (Additive.ofMul k)).symm)
  change φ = 0
  apply characterPullback_injective_of_finiteIndex i (h.finiteIndex t)
  rw [← hψ, hz, map_zero, map_zero]

theorem finrank_vertical :
    finrank ℝ (LinearMap.range (characterPullback ((deckPostcomp t.proj π).comp t.vertical))) =
      1 := by
  rw [range_characterPullback_of_central_finiteIndex _ _ (deckPostcomp_injective _ _)
    (h.finiteIndex t) (h.central_vertical t)]
  have hb := h.primary.2.1
  rw [t.firstBettiNumber_eq, finrank_realCharacters_lattice_extension t.vertical t.displacement
    t.displacement_surjective t.ker_displacement] at hb
  have he : finrank ℝ (LinearMap.range (characterPullback t.vertical)) + 2 = 1 + 2 :=
    by exact_mod_cast hb
  exact Nat.add_right_cancel he

theorem firstBettiNumber_of_baseCharacter_ne_one (hc : h.baseCharacter t ≠ 1) :
    firstBettiNumber Y = 1 := by
  have := finiteDimensional_realCharacters_lattice_extension t.vertical t.displacement
    t.displacement_surjective t.ker_displacement
  have := FiniteDimensional.of_injective (characterPullback (deckPostcomp t.proj π))
    (characterPullback_injective_of_finiteIndex _ (h.finiteIndex t))
  have : PathConnectedSpace Y := (h.quotient t).surjective.pathConnectedSpace
    (h.quotient t).continuous
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_quotient (h.quotient t) ((π ∘ t.proj) 0)
  rw [firstBettiNumber_eq_of_fundamentalGroup _ e, ← finrank_eq_rank, map_natCast,
    ← LinearMap.finrank_range_of_inj (h.vertical_restriction_injective t hc), h.finrank_vertical t,
    Nat.cast_one]

end IsPrimaryKodairaCover

end ComplexGeometry
