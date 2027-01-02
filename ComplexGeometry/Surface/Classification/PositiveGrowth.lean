module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.PlurigeneraGrowth
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalMovingGrowth
import ComplexGeometry.Manifold.Canonical.Growth.GrowthCriterion
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.Classification.CanonicalPencil
import ComplexGeometry.Surface.MinimalModel.Existence
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Growth in every sufficiently large degree on surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]

variable (d : finrank ℂ E = 2)
include d

theorem eventually_plurigenus_pos_of_kodairaDimension_one (hk : kodairaDimension E M = 1) :
    ∀ᶠ n : ℕ in atTop, 0 < plurigenus E M n := by
  obtain ⟨P⟩ := nonempty_minimalModel (X := M) d
  have hP := P.minimal.isProperlyEllipticSurface_of_kodairaDimension_one
    (P.kodairaDimension_eq.symm.trans hk)
  obtain ⟨B,t,c,a,hT,hK,hC,hN,p,hp⟩ := hP.1.2
  filter_upwards [hp.eventually_plurigenus_pos_of_kodairaDimension_one
    (P.minimal.isRelativelyMinimal p) hP.2] with n hn
  rwa [P.plurigenus_eq]

omit [ConnectedSpace M] in
theorem kodairaDimension_one_or_two_of_pos (hk : 0 < kodairaDimension E M) :
    kodairaDimension E M = 1 ∨ kodairaDimension E M = 2 := by
  obtain ⟨k,hk',he⟩ := exists_nat_kodairaDimension E M (kodairaDimension_nonneg_iff.mp hk.le)
  rw [d] at hk'
  have hp : 0 < k := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at he
    exact (ne_of_gt hk) he
  rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
  · exact Or.inl (by simpa using he)
  · exact Or.inr (by simpa using he)

theorem eventually_plurigenus_pos_of_kodairaDimension_pos (hk : 0 < kodairaDimension E M) :
    ∀ᶠ n : ℕ in atTop, 0 < plurigenus E M n := by
  rcases kodairaDimension_one_or_two_of_pos d hk with h | h
  · exact eventually_plurigenus_pos_of_kodairaDimension_one d h
  · exact eventually_plurigenus_pos_of_kodairaDimension_two d h

/-- The surface version of BHPV I.7.2. No arithmetic progression
or nonvanishing hypothesis on the individual degrees remains. -/
theorem eventually_plurigenera_two_sided_of_surface {k : ℕ} (hp : 0 < k)
    (hk : kodairaDimension E M = (k : WithBot ℕ∞)) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      (m + 1) ^ k ≤ B * plurigenus E M m ∧ plurigenus E M m ≤ C * (m + 1) ^ k := by
  obtain ⟨B,C,hB,hC,h⟩ := plurigenera_two_sided E M hk
  have hpos : 0 < kodairaDimension E M := by rw [hk]; exact_mod_cast hp
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [eventually_plurigenus_pos_of_kodairaDimension_pos d hpos] with n hn
  exact ⟨(h n).2 hn,(h n).1⟩

end ComplexGeometry
