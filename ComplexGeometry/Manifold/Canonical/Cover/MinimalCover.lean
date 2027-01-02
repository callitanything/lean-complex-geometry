module

import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Connectedness of a minimal cover trivializing the canonical bundle

Every nonempty clopen subset would already cover the base and its degree
would be divisible by the canonical order of the base.
-/

public section

open Set Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] {π : X → Y}
  [T2Space X] [T2Space Y] [CompactSpace X] [Nonempty X] [PreconnectedSpace Y]

theorem connectedSpace_of_minimal_cover
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (hX : canonicalOrder E X = 1)
    (hd : ∀ y, Nat.card {x : X // π x = y} ≤ canonicalOrder E Y) :
    ConnectedSpace X := by
  classical
  apply connectedSpace_iff_clopen.mpr
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases hempty : W = ∅
  · exact Or.inl hempty
  · right
    have hn : W.Nonempty := Set.ne_empty_iff_nonempty.mp hempty
    let : Nonempty W := hn.to_subtype
    let : CompactSpace W := isCompact_iff_compactSpace.mp hW.1.isCompact
    let hinc : IsLocalHomeomorph (Subtype.val : W → X) :=
      hW.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    let : ChartedSpace E W := liftAtlas E hinc
    let : IsManifold 𝓘(ℂ, E) ∞ W := isManifold_liftAtlas hinc
    have hincD : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : W → X) :=
      isLocalDiffeomorph_liftAtlas hinc
    have hWorder : canonicalOrder E W = 1 := by
      apply Nat.dvd_one.mp
      simpa [hX] using canonicalOrder_dvd_of_localDiffeomorph hincD
    let ψ : W → Y := π ∘ Subtype.val
    have hψ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ := by
      intro z
      exact (hincD z).comp _ _ (hπ z.val)
    obtain ⟨n, hnpos, hsheet⟩ := exists_finite_local_sheets hψ
    have hsheet' : HasLocalSheets E ψ n := hsheet
    obtain ⟨m, hmpos, hsheetX⟩ := exists_finite_local_sheets hπ
    have hsheetX' : HasLocalSheets E π m := hsheetX
    apply Set.eq_univ_iff_forall.mpr
    intro x
    let y := π x
    let inc : {z : W // ψ z = y} → {z : X // π z = y} :=
      fun z ↦ ⟨z.val.val, z.property⟩
    have hi : Injective inc := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {z : X // π z = y} ↦ z.val) hab
    have hcardW : Nat.card {z : W // ψ z = y} = n := hsheet'.card_fiber y
    have hcardX : Nat.card {z : X // π z = y} = m := hsheetX'.card_fiber y
    have hfiniteX : Finite {z : X // π z = y} :=
      (Nat.card_pos_iff.mp (hcardX ▸ hmpos)).2
    let : Finite {z : X // π z = y} := hfiniteX
    have hle : n ≤ m := by
      rw [← hcardW, ← hcardX]
      exact Nat.card_le_card_of_injective inc hi
    have hdvd : canonicalOrder E Y ∣ n := by
      have hv := canonicalOrder_dvd_mul_card_fiber hψ y
      simpa [hWorder, hcardW] using hv
    have hnm : n = m := by
      have horder : canonicalOrder E Y ≤ n := Nat.le_of_dvd hnpos hdvd
      exact le_antisymm hle ((hcardX ▸ hd y).trans horder)
    have hsurj : Surjective inc := (Nat.bijective_iff_injective_and_card inc).2
      ⟨hi, hcardW.trans (hnm.trans hcardX.symm)⟩ |>.2
    obtain ⟨z, hz⟩ := hsurj ⟨x, rfl⟩
    have he : z.val.val = x := congrArg Subtype.val hz
    exact he ▸ z.val.property

end ComplexGeometry
