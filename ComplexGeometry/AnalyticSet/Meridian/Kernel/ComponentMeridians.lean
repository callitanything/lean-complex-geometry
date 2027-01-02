module

import ComplexGeometry.AnalyticSet.Period.DensePeriod
public import ComplexGeometry.AnalyticSet.Meridian.Local.LocalMeridian
import ComplexGeometry.AnalyticSet.Meridian.Kernel.Filling
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# One generator along each connected part of the smooth locus

The chosen classes need only test periods near the chosen points.
For generation, require in addition that they bound filling disks.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {V : Opens M}
  [PreconnectedSpace M] {J : Type*} {D : J → Set M} {u : J → FirstHomology V}

namespace IsAnalyticComplement

variable (h : IsAnalyticComplement E ℂ V) (hn : (V : Set M).Nonempty)
  (hc : ∀ i, IsPreconnected (D i)) (hv : ∀ i, D i ⊆ (V : Set M)ᶜ)
  (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, D i))
  (hm : ∀ i, ∀ x ∈ D i, ∃ a, IsLocalMeridian V x a)
  (hu : ∀ i, ∃ x ∈ D i, IsLocalMeridian V x (u i))

include h hn hc hv hd hm hu

theorem existsUnique_period_of_localMeridians {R : Type} [AddCommGroup R]
    {L : FirstHomology V →+ R} (hz : ∀ i, L (u i) = 0) :
    ∃! K : FirstHomology M →+ R,
      K.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) = L := by
  apply h.existsUnique_period_of_dense _ hn
  apply hd.trans
  apply closure_mono
  apply iUnion_subset
  intro i y hy
  obtain ⟨x, hx, hl⟩ := hu i
  exact ⟨hv i hy, hl.propagate (hc i) (hv i) (hm i) hx (hz i) y hy⟩

theorem ker_firstHomology_map_eq_closure_localMeridians (hf : ∀ i, u i ∈ fillingMeridians E V) :
    (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker =
      AddSubgroup.closure (Set.range u) := by
  let H := AddSubgroup.closure (Set.range u)
  let q := QuotientAddGroup.mk' H
  have hq (i : J) : q (u i) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff (N := H) (u i)).mpr
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  obtain ⟨K, hK, _⟩ := h.existsUnique_period_of_localMeridians hn hc hv hd hm hu hq
  apply le_antisymm
  · intro a ha
    change a ∈ H
    apply (QuotientAddGroup.eq_zero_iff (N := H) a).mp
    change q a = 0
    rw [← hK, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp ha, map_zero]
  · rw [h.ker_firstHomology_map_eq_closure_fillingMeridians hn]
    apply (AddSubgroup.closure_le _).mpr
    rintro a ⟨i, rfl⟩
    exact AddSubgroup.subset_closure (hf i)

end IsAnalyticComplement

end ComplexGeometry
