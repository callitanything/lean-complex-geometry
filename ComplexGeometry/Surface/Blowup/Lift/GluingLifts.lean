module

public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# Gluing local lifts by uniqueness away from the center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] {f : B → X}

omit [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] in
theorem lift_germ_eq (hd : Dense {y | f y ≠ a}) {b : B} {g h : B → PointBlowup e a}
    (hg : ContinuousAt g b) (hh : ContinuousAt h b)
    (hfg : blowdown e a ∘ g =ᶠ[𝓝 b] f) (hfh : blowdown e a ∘ h =ᶠ[𝓝 b] f) :
    g b = h b := by
  have hgb : (g b).base = f b := hfg.eq_of_nhds
  have hhb : (h b).base = f b := hfh.eq_of_nhds
  by_cases hb : f b = a
  · apply PointReplacement.ext (hgb.trans hhb.symm)
    have hgdir : ContinuousAt (PointReplacement.direction ∘ g) b := by
      apply (PointReplacement.continuousAt_direction (p := g b) ?_).comp hg
      rw [hgb, hb]
      exact mem_centeredChart_source e a
    have hhdir : ContinuousAt (PointReplacement.direction ∘ h) b := by
      apply (PointReplacement.continuousAt_direction (p := h b) ?_).comp hh
      rw [hhb, hb]
      exact mem_centeredChart_source e a
    have := mem_closure_iff_nhdsWithin_neBot.mp (hd b)
    apply tendsto_nhds_unique_of_eventuallyEq
      (hgdir.tendsto.mono_left (nhdsWithin_le_nhds (s := {y | f y ≠ a})))
      (hhdir.tendsto.mono_left (nhdsWithin_le_nhds (s := {y | f y ≠ a})))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hfg,
      mem_nhdsWithin_of_mem_nhds hfh] with y hy hgy hhy
    change f y ≠ a at hy
    change (g y).base = f y at hgy
    change (h y).base = f y at hhy
    have heq : g y = h y := (PointReplacement.lift_base (hgy ▸ hy)).symm.trans
      ((congrArg (PointReplacement.lift (a := a)) (hgy.trans hhy.symm)).trans
        (PointReplacement.lift_base (hhy ▸ hy)))
    exact congrArg PointReplacement.direction heq
  · have hg' : (g b).base ≠ a := hgb ▸ hb
    have hh' : (h b).base ≠ a := hhb ▸ hb
    exact (PointReplacement.lift_base hg').symm.trans
      ((congrArg (PointReplacement.lift (a := a)) (hgb.trans hhb.symm)).trans
        (PointReplacement.lift_base hh'))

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
