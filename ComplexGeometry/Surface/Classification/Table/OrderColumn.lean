module

public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.Classification.Table.Columns
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition

/-!
# The canonical order of the minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

theorem canonicalOrder_eq_zero_of_kodairaDimension_ne_zero
    (hk : kodairaDimension E X ≠ 0) : canonicalOrder E M.Space = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro ht
  exact hk (M.kodairaDimension_eq.trans (kodairaDimension_eq_zero_of_torsion E M.Space ht
    ((mem_trivialDegrees_iff_order_dvd E M.Space _).mpr (dvd_refl _))))

theorem permitsCanonicalOrder (h : M.HasClass c) :
    c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) := by
  have hu := M.matches_of_hasClass h
  cases c <;> simp only [HasClass] at h <;> simp only [SurfaceClass.Matches] at hu
  · exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero (by simp [hu.1])
  · exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero (by simp [hu.1])
  · exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero (by simp [hu.1])
  · exact h.2.2
  · exact h.canonicalOrder_cases
  · rw [M.firstBettiNumber_eq]
    rcases h with hp | hs
    · exact Or.inl ⟨hp.2.1,hp.canonicalOrder_eq_one⟩
    · exact Or.inr ⟨hs.firstBettiNumber_eq_one,hs.canonicalOrder_cases⟩
  · exact h.2.1
  · exact h.canonicalOrder_eq_one
  · exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero (by simp [hu])
  · exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero (by simp [hu])

/-- Every minimal model in a row of Kodaira dimension zero has torsion
canonical bundle. -/
theorem canonicalOrder_pos_of_hasClass (h : M.HasClass c) (hk : kodairaDimension E X = 0) :
    0 < canonicalOrder E M.Space := by
  have he := M.matches_of_hasClass h
  have hn := M.permitsCanonicalOrder h
  cases c <;> simp [SurfaceClass.Matches,hk] at he <;>
    simp only [SurfaceClass.PermitsCanonicalOrder] at hn <;> omega

/-- In Kodaira dimension zero the order on the target is the first
positive pluricanonical degree on the source. The order is infinite
in all other rows and is then recorded as zero. -/
theorem canonicalOrder_eq_of_hasClass (h : M.HasClass c) :
    canonicalOrder E M.Space =
      if kodairaDimension E X = 0 then firstPluricanonicalDegree E X else 0 := by
  split
  · next hk => exact (M.firstPluricanonicalDegree_eq_order (M.canonicalOrder_pos_of_hasClass h hk)).symm
  · next hk => exact M.canonicalOrder_eq_zero_of_kodairaDimension_ne_zero hk

end ComplexGeometry.MinimalModel
