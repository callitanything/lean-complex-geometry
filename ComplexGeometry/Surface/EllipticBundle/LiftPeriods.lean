module

public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Topology.Covering.Deck.DeckInclusion
import ComplexGeometry.Algebra.Lattice.Complex.Overlattice
import ComplexGeometry.Surface.EllipticBundle.Deck
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck

/-!
# Lifting the periods of a product covering to a finite cover
-/

public section

open Function

namespace ComplexGeometry

namespace EllipticCoordinates

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)

theorem translatesBase : TranslatesBase t.proj := by
  constructor
  · intro g x
    rw [t.fst_smul, t.fst_smul g 0, Prod.fst_zero, add_zero, add_comm]
  · intro g hg x
    have hk : g ∈ t.displacement.ker := Multiplicative.ext (Subtype.ext hg)
    rw [t.ker_displacement] at hk
    obtain ⟨v, rfl⟩ := hk
    rw [t.vertical_smul, t.vertical_smul v 0, add_zero]

theorem horizontalPeriods_eq : horizontalPeriods t.proj = B := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods hv
    have he := congrArg f hw
    rw [t.base, t.base, translationProjection_eq_iff] at he
    simpa using he
  · intro v hv
    obtain ⟨g, hg⟩ := t.displacement_surjective (Multiplicative.ofAdd (⟨v, hv⟩ : B))
    apply horizontalPeriods_of_deck_shift (g := g)
    intro x
    rw [t.fst_smul, hg, add_comm]
    rfl

omit [T2Space X] [IsZLattice ℝ F] in
theorem fiberPeriods_eq : fiberPeriods t.proj = F := by
  ext v
  rw [mem_fiberPeriods_iff]
  simp [t.vertical_eq_iff]

end EllipticCoordinates

namespace TranslatesBase

variable {X Y : Type*} {q : ℂ × ℂ → X} {π : X → Y}

theorem of_comp (h : TranslatesBase (π ∘ q)) : TranslatesBase q :=
  ⟨fun g ↦ h.horizontal (deckPostcomp q π g), fun g ↦ h.vertical (deckPostcomp q π g)⟩

variable [TopologicalSpace X] [TopologicalSpace Y]
  (h : TranslatesBase (π ∘ q)) (hq : IsQuotientCoveringMap q (deck q))
  (hp : IsQuotientCoveringMap (π ∘ q) (deck (π ∘ q)))
  (hπ : IsCoveringMap π) (hfin : ∀ y, Finite {x // π x = y})

include h hq hp hπ hfin

theorem lift_horizontalPeriods [DiscreteTopology (horizontalPeriods (π ∘ q))]
    [IsZLattice ℝ (horizontalPeriods (π ∘ q))] :
    ∃ _ : DiscreteTopology (horizontalPeriods q), IsZLattice ℝ (horizontalPeriods q) := by
  apply isZLattice_of_contains_multiples (horizontalPeriods (π ∘ q))
  · intro v hv
    obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods hv
    have hm := h.sub_mem_horizontalPeriods hp (v, w) 0 (congrArg π hw)
    simpa using hm
  intro v hv
  obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods hv
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hp 0 (v, w) hw.symm
  obtain ⟨n, hn, H⟩ := exists_pow_deckPostcomp hπ hfin hq.continuous
  obtain ⟨k, hk⟩ := H g
  refine ⟨n, hn, horizontalPeriods_of_deck_shift (g := k) ?_⟩
  intro x
  rw [← deckPostcomp_smul q π k, hk, horizontal_pow (h.horizontal g), hg]

theorem lift_fiberPeriods [DiscreteTopology (fiberPeriods (π ∘ q))]
    [IsZLattice ℝ (fiberPeriods (π ∘ q))] :
    ∃ _ : DiscreteTopology (fiberPeriods q), IsZLattice ℝ (fiberPeriods q) := by
  apply isZLattice_of_contains_multiples (fiberPeriods (π ∘ q))
  · intro v hv
    exact mem_fiberPeriods_iff.mpr (fun z w ↦ congrArg π (mem_fiberPeriods_iff.mp hv z w))
  intro v hv
  have hv' := mem_fiberPeriods_iff.mp hv 0 0
  rw [zero_add] at hv'
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hp 0 (0, v) hv'.symm
  obtain ⟨n, hn, H⟩ := exists_pow_deckPostcomp hπ hfin hq.continuous
  obtain ⟨k, hk⟩ := H g
  have he : k • (0 : ℂ × ℂ) = (0, n • v) := by
    rw [← deckPostcomp_smul q π k, hk, vertical_pow
      (h.vertical g (congrArg Prod.fst hg)), hg, add_zero]
  have hc := deck.proj_smul k (0 : ℂ × ℂ)
  rw [he] at hc
  refine ⟨n, hn, ?_⟩
  simpa using (h.of_comp.vertical_eq_iff hq 0 _ 0).mp hc

end TranslatesBase

end ComplexGeometry
