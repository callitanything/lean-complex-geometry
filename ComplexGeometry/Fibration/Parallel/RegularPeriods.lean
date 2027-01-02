module

import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.AnalyticSet.Meridian.Kernel.Filling
import ComplexGeometry.AnalyticSet.Period.CharacterExtension
import ComplexGeometry.Topology.Betti.VerticalCharacter
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
public import ComplexGeometry.AnalyticSet.Regular.RegularDensity
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
import ComplexGeometry.Fibration.RegularValue.RegularTrace

/-!
# Extending a period across singular fibers in arbitrary dimensions

The disc test is made on the regular tube. It is enough to detect
a nonzero period on a single connected regular fiber.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [T2Space B]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f)

variable [PreconnectedSpace X] {R : Type*} [AddCommGroup R]
  {L : FirstHomology (fiberTube hf.continuous (regularValueLocus hf hp)) →+ R}

/-- The inclusion of the regular tube induces a surjection on first homology. -/
theorem surjective_firstHomology_map_regularTube [Nonempty B] (hs : Surjective f) :
    Surjective (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(fiberTube hf.continuous (regularValueLocus hf hp), X))) :=
  (isAnalyticSubset_compl_regularTube hf hp).surjective_firstHomology_map
    (nonempty_regularTube hf hp hs)

theorem ker_firstHomology_map_regularTube [Nonempty B] (hs : Surjective f) :
    (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ :
      C(fiberTube hf.continuous (regularValueLocus hf hp), X))).ker =
      AddSubgroup.closure (chartMeridians E (fiberTube hf.continuous (regularValueLocus hf hp))) :=
  (isAnalyticSubset_compl_regularTube hf hp).ker_firstHomology_map_eq_closure_chartMeridians
    (nonempty_regularTube hf hp hs)

theorem existsUnique_period_iff_regularTube_meridians [Nonempty B] (hs : Surjective f) :
    (∃! M : FirstHomology X →+ R, M.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(fiberTube hf.continuous (regularValueLocus hf hp), X))) = L) ↔
      chartMeridians E (fiberTube hf.continuous (regularValueLocus hf hp)) ⊆ L.ker :=
  (isAnalyticSubset_compl_regularTube hf hp).existsUnique_period_iff_meridians
    (nonempty_regularTube hf hp hs)

theorem existsUnique_period_of_regularTube [Nonempty B] (hs : Surjective f)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,E) L) :
    ∃! M : FirstHomology X →+ R, M.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(fiberTube hf.continuous (regularValueLocus hf hp), X))) = L :=
  (isAnalyticSubset_compl_regularTube hf hp).existsUnique_period_of_puncturedDiscs
    (nonempty_regularTube hf hp hs) hd

theorem firstBettiNumber_add_one_le_of_regularPeriod [PreconnectedSpace B]
    {L : FirstHomology (fiberTube hf.continuous (regularValueLocus hf hp)) →+ ℝ}
    (hd : ZeroOnChartDiscs E L)
    (b : regularValueLocus hf hp) (hc : IsConnected (f ⁻¹' {b.val}))
    (a : FirstHomology (f ⁻¹' {b.val}))
    (hn : L (FirstHomology.map (⟨fiberToTube hf b, (isEmbedding_fiberToTube hf b).continuous⟩ :
      C(f ⁻¹' {b.val},fiberTube hf.continuous (regularValueLocus hf hp))) a) ≠ 0) :
    firstBettiNumber B + 1 ≤ firstBettiNumber X := by
  let : Nonempty B := ⟨b.val⟩
  have hb := (mem_regularValueLocus hf hp _).mp b.property
  have hs := surjective_of_nonempty_regularFiber hf hp hb hc.nonempty
  obtain ⟨M,he,_⟩ :=
    (existsUnique_period_iff_regularTube_meridians hf hp hs).mpr (zeroOnChartDiscs_iff.mp hd)
  have hsur := surjective_firstHomology_map_of_one_regularFiber hf hp hb hc
  refine firstBettiNumber_add_one_le_of_character hsur (L := M)
    (FirstHomology.map_fiber (⟨f,hf.continuous⟩ : C(X,B)) (b := b.val) a) ?_
  rw [← he, AddMonoidHom.comp_apply, ← FirstHomology.map_comp] at hn
  exact hn

end ComplexGeometry
