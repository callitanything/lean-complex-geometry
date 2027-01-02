module

public import ComplexGeometry.Surface.Kodaira.Group.PlaneDeck
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import ComplexGeometry.Algebra.Lattice.Complex.Overlattice
public import ComplexGeometry.Surface.Kodaira.Presentation
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Surface.Kodaira.Map.MapTower
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Elliptic curves from the vertical lines of the affine universal cover

The vertical period lattice can grow over a point with stabilizer in
the base action. It stays commensurable with the original fiber lattice.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.IsPrimaryKodairaCover

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace V] [ChartedSpace E V] [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {d : KodairaData} {p : ℂ × ℂ → V} {π : V → Y} (h : IsPrimaryKodairaCover E π)
  (hp : d.IsPresentation E p)

include h hp

theorem line_period (b w v : ℂ) (he : π (p (b, w)) = π (p (b, v))) :
    ∃ g : deck (π ∘ p), ∀ z : ℂ, g • (b, z) = (b, z + (w - v)) := by
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient (h.plane_quotient hp) (b, v) (b, w)
    he.symm
  obtain ⟨A, ha, _, hr⟩ := h.plane_deck hp g
  rw [ha] at hg
  simp only [AffineFiberMap.apply, Prod.mk.injEq, hr, one_mul] at hg
  refine ⟨g, fun z ↦ ?_⟩
  rw [ha]
  simp only [AffineFiberMap.apply, hg.1, hr, one_mul, Prod.mk.injEq, true_and]
  linear_combination hg.2

theorem line_eq_iff (b w v : ℂ) : π (p (b, w)) = π (p (b, v)) ↔
    w - v ∈ translationPeriods (fun z : ℂ ↦ π (p (b, z))) := by
  rw [mem_translationPeriods]
  constructor
  · intro he
    obtain ⟨g, hg⟩ := h.line_period hp b w v he
    intro z
    change (π ∘ p) (b, z + (w - v)) = (π ∘ p) (b, z)
    rw [← hg]
    exact deck.proj_smul g _
  intro he
  simpa only [add_sub_cancel] using he v

theorem line_lattice (b : ℂ) :
    let L := translationPeriods (fun z : ℂ ↦ π (p (b, z)))
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
  obtain ⟨n, hn, H⟩ := exists_pow_deckPostcomp h.finiteCovering.1 h.finiteCovering.2
    hp.quotient.continuous
  apply isZLattice_of_bounded_denominators d.fiber _ _ hn
  · intro v hv
    have he : π (p (b, v)) = π (p (b, 0)) := by
      simpa using (mem_translationPeriods.mp hv) 0
    obtain ⟨g, hg⟩ := h.line_period hp _ _ _ he
    simp only [sub_zero] at hg
    have hm (m : ℕ) : g ^ m • (b, (0 : ℂ)) = (b, m • v) := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_smul, ih, hg, succ_nsmul]
    obtain ⟨k, hk⟩ := H g
    have hh := deck.proj_smul k (b, (0 : ℂ))
    rw [← deckPostcomp_smul p π k, hk, hm, hp.vertical_eq_iff, sub_zero] at hh
    exact hh
  intro v hv
  apply mem_translationPeriods.mpr
  intro z
  exact congrArg π ((hp.vertical_eq_iff b _ _).mpr (by simpa using hv))

end ComplexGeometry.IsPrimaryKodairaCover
