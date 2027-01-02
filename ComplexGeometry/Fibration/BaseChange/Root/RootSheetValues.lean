module

public import ComplexGeometry.Fibration.BaseChange.Root.RootSheetGerm
import ComplexGeometry.Manifold.Covering.Lift.InverseSheets
import ComplexGeometry.Fibration.BaseChange.Root.RootBaseChange
import ComplexGeometry.Fibration.BaseChange.Root.RootBranches
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Pointwise roots and separation of sheets over a chart
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem eventually_branchAt (x : M) :
    ∀ᶠ a in 𝓝 (chartAt E x x),
      (∀ w : ℂ, w ^ D.multiplicity = f ((chartAt E x).symm a) ↔ ∃ i, w = D.branchAt x i a) ∧
        (f ((chartAt E x).symm a) ≠ 0 → Injective (fun i ↦ D.branchAt x i a)) := by
  have ht : Tendsto (chartAt E x).symm (𝓝 (chartAt E x x)) (𝓝 x) := by
    simpa only [(chartAt E x).left_inv (mem_chart_source E x)] using
      (chartAt E x).continuousAt_symm ((chartAt E x).map_source (mem_chart_source E x)) |>.tendsto
  have hnear := ht.eventually (D.hasLocalSheets.eventually_localInverse D.isLocalDiffeomorph_projection x)
  filter_upwards [hnear] with a ha
  obtain ⟨e, he⟩ := ha
  have hp (i : D.Sheet x) : D.projection ((D.isLocalDiffeomorph_projection i.val).localInverse
      ((chartAt E x).symm a)) = (chartAt E x).symm a := by
    rw [← he i]
    exact (e i).property
  refine ⟨?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨r, hr⟩ := D.surjective_toBaseChange ⟨((chartAt E x).symm a, w), hw⟩
      have hbase : D.projection r = (chartAt E x).symm a := congrArg Prod.fst (congrArg Subtype.val hr)
      have hparam : D.parameter r = w := congrArg Prod.snd (congrArg Subtype.val hr)
      obtain ⟨i, hi⟩ := e.surjective ⟨r, hbase⟩
      refine ⟨i, ?_⟩
      change w = D.parameter ((D.isLocalDiffeomorph_projection i.val).localInverse ((chartAt E x).symm a))
      exact hparam.symm.trans (congrArg D.parameter ((congrArg Subtype.val hi).symm.trans (he i)))
    · rintro ⟨i, rfl⟩
      change D.parameter ((D.isLocalDiffeomorph_projection i.val).localInverse
        ((chartAt E x).symm a)) ^ D.multiplicity = _
      rw [D.parameter_pow, hp i]
  · intro hne i j hij
    apply e.injective
    apply Subtype.ext
    rw [he i, he j]
    apply D.injOn_toBaseChange
    · intro hz
      exact hne (by rw [← hp i, ← D.parameter_pow, hz, zero_pow D.positive.ne'])
    · intro hz
      exact hne (by rw [← hp j, ← D.parameter_pow, hz, zero_pow D.positive.ne'])
    · apply Subtype.ext
      change (D.projection ((D.isLocalDiffeomorph_projection i.val).localInverse ((chartAt E x).symm a)),
        D.parameter ((D.isLocalDiffeomorph_projection i.val).localInverse ((chartAt E x).symm a))) =
        (D.projection ((D.isLocalDiffeomorph_projection j.val).localInverse ((chartAt E x).symm a)),
        D.parameter ((D.isLocalDiffeomorph_projection j.val).localInverse ((chartAt E x).symm a)))
      change D.parameter ((D.isLocalDiffeomorph_projection i.val).localInverse ((chartAt E x).symm a)) =
        D.parameter ((D.isLocalDiffeomorph_projection j.val).localInverse ((chartAt E x).symm a)) at hij
      rw [hp i, hp j, hij]

end RootPresentation

end ComplexGeometry
