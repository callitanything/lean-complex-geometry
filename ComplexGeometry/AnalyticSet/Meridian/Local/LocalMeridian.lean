module

public import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# One local meridian suffices along a connected stratum

The locus where a given period vanishes locally is open. A single
meridian testing all nearby points makes the opposite locus relatively
open on the stratum as well.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X : Type} [TopologicalSpace X] {U : Opens X} {x : X}
  {u : FirstHomology U} {R : Type} [AddCommGroup R] {L : FirstHomology U →+ R}

/-- This class tests local vanishing at every nearby missing point.
This condition alone is insensitive to the sign of the class. -/
def IsLocalMeridian (U : Opens X) (x : X) (u : FirstHomology U) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ∉ U → ∀ {A : Type} [AddCommGroup A] (K : FirstHomology U →+ A),
    LocallyZeroPeriodAt (U : Set X) K y ↔ K u = 0

theorem MeridianBox.isLocalMeridian {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    (e : MeridianBox U B) (hx : x ∈ e.patch) (b : B) :
    IsLocalMeridian U x (UpperDisc.meridian (e.slice b)) := by
  refine ⟨e.patch, e.patch.isOpen.mem_nhds hx, ?_⟩
  intro y hy hyn A _ K
  exact e.locallyZero_iff hy hyn b

theorem IsLocalMeridian.locallyZero_iff (h : IsLocalMeridian U x u) (hx : x ∉ U) :
    LocallyZeroPeriodAt (U : Set X) L x ↔ L u = 0 := by
  obtain ⟨W, hW, ht⟩ := h
  exact ht x (mem_of_mem_nhds hW) hx L

theorem IsLocalMeridian.propagate {D : Set X} (hc : IsPreconnected D)
    (hv : D ⊆ (U : Set X)ᶜ) (hm : ∀ y ∈ D, ∃ a, IsLocalMeridian U y a)
    (hx : x ∈ D) (h : IsLocalMeridian U x u) (hz : L u = 0) :
    ∀ y ∈ D, LocallyZeroPeriodAt (U : Set X) L y := by
  classical
  let P : Set X := {z | LocallyZeroPeriodAt (U : Set X) L z}
  let Q : Set X := interior {z | z ∈ D → ¬ LocallyZeroPeriodAt (U : Set X) L z}
  have hP : IsOpen P := isOpen_locallyZeroPeriodAt (U : Set X) L
  have hQ : IsOpen Q := isOpen_interior
  have hcover : D ⊆ P ∪ Q := by
    intro y hy
    by_cases hpy : LocallyZeroPeriodAt (U : Set X) L y
    · exact Or.inl hpy
    · right
      obtain ⟨v, W, hW, ht⟩ := hm y hy
      have hnv : L v ≠ 0 := by
        intro hv0
        exact hpy ((ht y (mem_of_mem_nhds hW) (hv hy) L).mpr hv0)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hW] with z hzW hzD
      intro hpz
      exact hnv ((ht z hzW (hv hzD) L).mp hpz)
  have hdis : D ∩ (P ∩ Q) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyQ := interior_subset hy.2.2
    exact hyQ hy.1 hy.2.1
  have hxP : x ∈ P := (h.locallyZero_iff (hv hx)).mpr hz
  rcases (isPreconnected_iff_subset_of_disjoint.mp hc) P Q hP hQ hcover hdis with hDP | hDQ
  · exact hDP
  · have hq := interior_subset (hDQ hx)
    exact False.elim (hq hx hxP)

end ComplexGeometry
