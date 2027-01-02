module

import ComplexGeometry.Topology.Map.LocalHomeomorphism.CompactLocalSection
import ComplexGeometry.LineBundle.Root.Lift
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.LineBundle.Root.Basic

/-!
# Extending a continuous root on a compact set to a holomorphic root nearby
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {L : LineCocycle E M ι} {n : ℕ} {s : (L.power n).sections}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

theorem exists_frame_root_of_compact {S : Set M} (hS : IsCompact S)
    (v : S → L.Root s hn hs) (hv : Continuous v) (he : ∀ x, (v x).base = x.val) :
    ∃ (U : Opens M) (h : S ⊆ U) (t : L.sectionsOn U),
      (∀ x, t.val x ≠ 0) ∧ (∀ x, t.val x ^ n = s.val x.val) ∧
      ∀ x : S, t.val ⟨x.val, h x.property⟩ = (v x).value := by
  obtain ⟨U, h, w, hw, hbase, hrestrict⟩ :=
    exists_section_near_compact isLocalHomeomorph_base hS v hv he
  have hcomp : base ∘ w = (Subtype.val : U → M) := funext hbase
  let t := liftEquiv (hn := hn) (hs := hs) (contMDiff_subtypeVal (U := U))
    ⟨w, hw, hcomp⟩
  refine ⟨U, h, t.val, ?_, t.property, ?_⟩
  · intro x
    exact (w x).value_ne_zero
  · intro x
    change (w ⟨x.val, h x.property⟩).value = (v x).value
    rw [hrestrict x]

end LineCocycle.Root

end ComplexGeometry
