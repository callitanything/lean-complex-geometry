module

import ComplexGeometry.Topology.FiberBundle.Transport.MarkingMonodromy
public import Mathlib.GroupTheory.OrderOfElement
public import ComplexGeometry.Topology.FiberBundle.Transport.ReturnHomotopy

/-!
# A common multiple acting trivially on every return
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open RationalCohomology Multiplicative

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B} (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  [T2Space X] [CompactSpace F]
  (he : Continuous fun z : ℂ × F ↦ (e z.1 z.2).val)

include he in
theorem exists_nsmul_markingReturn (n : ℕ)
    (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap n).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : translationPeriods u,
      pullback (markingReturn e (m • w)).toContinuousMap n = LinearMap.id := by
  let χ := markingMonodromy e he n
  have hi : Injective (fun g : χ.range ↦ g.val.toLinearMap) := by
    intro a b h
    exact Subtype.ext (LinearEquiv.ext (LinearMap.congr_fun h))
  let := hf.to_subtype
  let : Finite χ.range := Finite.of_injective
    (fun g : χ.range ↦ (⟨g.val.toLinearMap, by
      obtain ⟨x,hx⟩ := g.property
      exact ⟨x.toAdd, congrArg LinearEquiv.toLinearMap hx⟩⟩ :
        ↥(Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap n)))
    (fun _ _ h ↦ hi (congrArg Subtype.val h))
  refine ⟨Nat.card χ.range, Nat.card_pos, fun w ↦ ?_⟩
  let x := Multiplicative.ofAdd w
  have h := pow_card_eq_one' (x := (⟨χ x, ⟨x,rfl⟩⟩ : χ.range))
  have hh : χ (x ^ Nat.card χ.range) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val h
  change homeomorphPullback (markingReturn e ((x ^ Nat.card χ.range).toAdd)) n = 1 at hh
  rw [toAdd_pow] at hh
  exact congrArg LinearEquiv.toLinearMap hh

end ComplexGeometry
