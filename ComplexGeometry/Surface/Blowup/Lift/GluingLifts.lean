module

public import ComplexGeometry.Surface.Blowup.Transform.Arc

/-!
# Gluing local lifts by uniqueness away from the centre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] {f : B → X}

omit [IsManifold 𝓘(ℂ,E) ∞ X] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] in
theorem lift_germ_eq (hd : Dense {y | f y ≠ a}) {b : B} {g h : B → PointBlowup e a}
    (hg : ContinuousAt g b) (hh : ContinuousAt h b)
    (hfg : blowdown e a ∘ g =ᶠ[𝓝 b] f) (hfh : blowdown e a ∘ h =ᶠ[𝓝 b] f) :
    g b = h b := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (hd b)
  apply tendsto_nhds_unique_of_eventuallyEq
    (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {y | f y ≠ a})))
    (hh.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hfg,
    mem_nhdsWithin_of_mem_nhds hfh] with y hy hgy hhy
  change f y ≠ a at hy
  change blowdown e a (g y) = f y at hgy
  change blowdown e a (h y) = f y at hhy
  exact (show lift e a (f y) = g y by
    rw [← hgy]; exact PointReplacement.lift_base (hgy ▸ hy : blowdown e a (g y) ≠ a)).symm.trans
    (show lift e a (f y) = h y by
      rw [← hhy]; exact PointReplacement.lift_base (hhy ▸ hy : blowdown e a (h y) ≠ a))

theorem existsUnique_lift_of_germs (hd : Dense {y | f y ≠ a})
    (h : ∀ b, ∃ g : B → PointBlowup e a, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ g b ∧
      blowdown e a ∘ g =ᶠ[𝓝 b] f) :
    ∃! g : B → PointBlowup e a, ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ g ∧ blowdown e a ∘ g = f := by
  choose g hg he using h
  refine ⟨fun y ↦ g y y, ⟨fun y ↦ ?_,funext fun y ↦ (he y).eq_of_nhds⟩,?_⟩
  · apply (hg y).congr_of_eventuallyEq
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((hg y).of_le (by simp))
    filter_upwards [hn,(he y).eventually_nhds] with z hz hez
    exact lift_germ_eq e a hd (hg z).continuousAt hz.continuousAt (he z) hez
  · rintro u ⟨hu,heu⟩
    exact funext fun y ↦ lift_germ_eq e a hd (hu y).continuousAt (hg y).continuousAt
      (eventuallyEq_of_mem (univ_mem) fun z _ ↦ congrFun heu z) (he y)

end PointBlowup

end ComplexGeometry
